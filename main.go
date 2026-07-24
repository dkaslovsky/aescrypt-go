// Command aescrypt-go encrypts and decrypts files in the AES Crypt stream
// format. It writes format version 3 (current AES Crypt) and reads both
// version 2 (AES Crypt v2/early v3) and version 3.
package main

import (
	"bufio"
	"crypto/aes"
	"crypto/cipher"
	"crypto/hmac"
	"crypto/rand"
	"crypto/sha256"
	"crypto/sha512"
	"crypto/subtle"
	"encoding/binary"
	"flag"
	"fmt"
	"io"
	"os"
	"strings"
	"unicode/utf16"
)

const (
	v2StretchIterations = 8192
	v3DefaultIterations = 300_000
	keySize             = 32
	blockSize           = 16
)

func main() {
	if len(os.Args) < 2 {
		usage()
		os.Exit(1)
	}
	cmd := os.Args[1]
	if cmd != "encrypt" && cmd != "decrypt" {
		usage()
		os.Exit(1)
	}

	fs := flag.NewFlagSet(cmd, flag.ExitOnError)
	passwordFile := fs.String("password-file", "", "path to a file containing the password (optional; if omitted, you will be prompted)")
	fs.Usage = usage
	fs.Parse(os.Args[2:])

	if fs.NArg() != 2 {
		usage()
		os.Exit(1)
	}
	inPath, outPath := fs.Arg(0), fs.Arg(1)

	password := ""
	if *passwordFile != "" {
		var err error
		password, err = readPasswordFile(*passwordFile)
		if err != nil {
			fmt.Fprintln(os.Stderr, "error:", err)
			os.Exit(1)
		}
	} else {
		password = readPassword("Password: ")
	}

	var err error
	switch cmd {
	case "encrypt":
		err = encryptFile(inPath, outPath, password)
	case "decrypt":
		err = decryptFile(inPath, outPath, password)
	}
	if err != nil {
		fmt.Fprintln(os.Stderr, "error:", err)
		os.Exit(1)
	}
}

func usage() {
	fmt.Fprintf(os.Stderr, "usage: %s encrypt [-password-file path] <input> <output.aes>\n", os.Args[0])
	fmt.Fprintf(os.Stderr, "       %s decrypt [-password-file path] <input.aes> <output>\n", os.Args[0])
	fmt.Fprintf(os.Stderr, "\nIf -password-file is omitted, you will be prompted for the password.\n")
}

func readPassword(prompt string) string {
	fmt.Fprint(os.Stderr, prompt)
	line, _ := bufio.NewReader(os.Stdin).ReadString('\n')
	return strings.TrimRight(line, "\r\n")
}

// readPasswordFile reads a password from the given file, stripping a single
// trailing newline (and preceding carriage return, if any).
func readPasswordFile(path string) (string, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return "", fmt.Errorf("reading password file: %w", err)
	}
	return strings.TrimRight(string(data), "\r\n"), nil
}

func decryptFile(inPath, outPath, password string) error {
	data, err := os.ReadFile(inPath)
	if err != nil {
		return err
	}

	plaintext, err := decrypt(data, password)
	if err != nil {
		return err
	}

	return os.WriteFile(outPath, plaintext, 0o600)
}

func encryptFile(inPath, outPath, password string) error {
	plaintext, err := os.ReadFile(inPath)
	if err != nil {
		return err
	}

	data, err := encrypt(plaintext, password)
	if err != nil {
		return err
	}

	return os.WriteFile(outPath, data, 0o600)
}

// encrypt produces an AES Crypt stream format version 3 file:
//
//	"AES" | 0x03 | 0x00 | 0x0000 (no extensions)
//	kdfIterations(4) | iv1(16) | encKeyBlock(48) | hmac1(32) | ciphertext | hmac0(32)
//
// See the decrypt doc comment for what each field contains; encrypt is its
// mirror image, generating random iv1, iv0, and sessionKey.
func encrypt(plaintext []byte, password string) ([]byte, error) {
	iv1, err := randomBytes(blockSize)
	if err != nil {
		return nil, err
	}
	iv0, err := randomBytes(blockSize)
	if err != nil {
		return nil, err
	}
	sessionKey, err := randomBytes(keySize)
	if err != nil {
		return nil, err
	}

	key1 := pbkdf2HMACSHA512(password, iv1, v3DefaultIterations, keySize)

	ivAndKey := append(append([]byte{}, iv0...), sessionKey...)
	encKeyBlock, err := cbcEncrypt(key1, iv1, ivAndKey)
	if err != nil {
		return nil, err
	}
	hmac1 := computeHMAC(key1, append(append([]byte{}, encKeyBlock...), 3))

	ciphertext, err := cbcEncrypt(sessionKey, iv0, padPKCS7(plaintext))
	if err != nil {
		return nil, err
	}
	hmac0 := computeHMAC(sessionKey, ciphertext)

	out := make([]byte, 0, 5+2+4+len(iv1)+len(encKeyBlock)+len(hmac1)+len(ciphertext)+len(hmac0))
	out = append(out, "AES"...)
	out = append(out, 3, 0) // version, reserved
	out = append(out, 0, 0) // no extensions
	iterBytes := make([]byte, 4)
	binary.BigEndian.PutUint32(iterBytes, v3DefaultIterations)
	out = append(out, iterBytes...)
	out = append(out, iv1...)
	out = append(out, encKeyBlock...)
	out = append(out, hmac1...)
	out = append(out, ciphertext...)
	out = append(out, hmac0...)
	return out, nil
}

// decrypt handles both AES Crypt stream formats:
//
// Common header:
//
//	"AES" | version(1) | reserved(1) | extensions... | 0x0000
//
// Version 2 (version byte 0x02) then has:
//
//	iv1(16) | encKeyBlock(48) | hmac1(32) | ciphertext(N%16==0) | fs16(1) | hmac0(32)
//
// key1 is derived by 8192 rounds of SHA-256 stretching of iv1 and the
// UTF-16LE password. encKeyBlock is AES-256-CBC(key1, iv1) of
// iv0(16)||sessionKey(32); hmac1 = HMAC-SHA256(key1, encKeyBlock).
// ciphertext is AES-256-CBC(sessionKey, iv0); hmac0 = HMAC-SHA256(sessionKey,
// ciphertext). fs16 records len(plaintext)%16 to strip the non-PKCS7 padding.
//
// Version 3 (version byte 0x03) then has:
//
//	kdfIterations(4) | iv1(16) | encKeyBlock(48) | hmac1(32) | ciphertext | hmac0(32)
//
// key1 is derived via PBKDF2-HMAC-SHA512(password as UTF-8, salt=iv1,
// iterations=kdfIterations, dkLen=32). encKeyBlock is AES-256-CBC(key1, iv1)
// of iv0(16)||sessionKey(32); hmac1 = HMAC-SHA256(key1, encKeyBlock ||
// version byte). ciphertext is AES-256-CBC(sessionKey, iv0) of PKCS7-padded
// plaintext; hmac0 = HMAC-SHA256(sessionKey, ciphertext).
func decrypt(data []byte, password string) ([]byte, error) {
	r := &byteReader{data: data}

	magic, err := r.take(3)
	if err != nil {
		return nil, fmt.Errorf("reading magic: %w", err)
	}
	if string(magic) != "AES" {
		return nil, fmt.Errorf("not an AES Crypt file (bad magic bytes)")
	}

	versionB, err := r.take(1)
	if err != nil {
		return nil, fmt.Errorf("reading version: %w", err)
	}
	version := versionB[0]
	if version != 2 && version != 3 {
		return nil, fmt.Errorf("unsupported file format version %d (this tool supports versions 2 and 3)", version)
	}

	if _, err := r.take(1); err != nil { // reserved byte
		return nil, fmt.Errorf("reading reserved byte: %w", err)
	}

	for { // extensions: (2-byte big-endian length, data)*, terminated by length 0
		lenBytes, err := r.take(2)
		if err != nil {
			return nil, fmt.Errorf("reading extension length: %w", err)
		}
		extLen := int(binary.BigEndian.Uint16(lenBytes))
		if extLen == 0 {
			break
		}
		if _, err := r.take(extLen); err != nil {
			return nil, fmt.Errorf("reading extension data: %w", err)
		}
	}

	var kdfIterations uint32
	if version == 3 {
		iterBytes, err := r.take(4)
		if err != nil {
			return nil, fmt.Errorf("reading KDF iteration count: %w", err)
		}
		kdfIterations = binary.BigEndian.Uint32(iterBytes)
	}

	iv1, err := r.take(blockSize)
	if err != nil {
		return nil, fmt.Errorf("reading iv1: %w", err)
	}

	encKeyBlock, err := r.take(blockSize + keySize)
	if err != nil {
		return nil, fmt.Errorf("reading encrypted key block: %w", err)
	}

	hmac1, err := r.take(sha256.Size)
	if err != nil {
		return nil, fmt.Errorf("reading hmac1: %w", err)
	}

	var key1 []byte
	hmac1Data := encKeyBlock
	if version == 2 {
		key1 = stretchPasswordV2(password, iv1)
	} else {
		key1 = pbkdf2HMACSHA512(password, iv1, int(kdfIterations), keySize)
		hmac1Data = append(append([]byte{}, encKeyBlock...), version)
	}

	if !validHMAC(key1, hmac1Data, hmac1) {
		return nil, fmt.Errorf("incorrect password or corrupted file")
	}

	ivAndKey, err := cbcDecrypt(key1, iv1, encKeyBlock)
	if err != nil {
		return nil, err
	}
	iv0, sessionKey := ivAndKey[:blockSize], ivAndKey[blockSize:]

	rest := data[r.pos:]
	if len(rest) < sha256.Size {
		return nil, fmt.Errorf("truncated file")
	}
	hmac0 := rest[len(rest)-sha256.Size:]

	var ciphertext []byte
	var fs16 byte
	if version == 2 {
		if len(rest) < 1+sha256.Size {
			return nil, fmt.Errorf("truncated file")
		}
		ciphertext = rest[:len(rest)-1-sha256.Size]
		fs16 = rest[len(rest)-1-sha256.Size]
	} else {
		ciphertext = rest[:len(rest)-sha256.Size]
	}

	if len(ciphertext)%blockSize != 0 {
		return nil, fmt.Errorf("corrupted file: ciphertext is not a multiple of the block size")
	}

	if !validHMAC(sessionKey, ciphertext, hmac0) {
		return nil, fmt.Errorf("HMAC verification failed: incorrect password or corrupted file")
	}

	plaintext, err := cbcDecrypt(sessionKey, iv0, ciphertext)
	if err != nil {
		return nil, err
	}

	if version == 2 {
		toRemove := (blockSize - int(fs16)) % blockSize
		return plaintext[:len(plaintext)-toRemove], nil
	}
	return unpadPKCS7(plaintext)
}

// stretchPasswordV2 derives the 32-byte key-encrypting key for format
// version 2: seed = iv1 || 16 zero bytes, then 8192 rounds of
// digest = SHA256(digest || password-as-UTF-16LE).
func stretchPasswordV2(password string, iv1 []byte) []byte {
	passUTF16LE := utf16leBytes(password)

	digest := make([]byte, 0, blockSize+blockSize)
	digest = append(digest, iv1...)
	digest = append(digest, make([]byte, blockSize)...)

	for i := 0; i < v2StretchIterations; i++ {
		h := sha256.New()
		h.Write(digest)
		h.Write(passUTF16LE)
		digest = h.Sum(nil)
	}
	return digest
}

func utf16leBytes(s string) []byte {
	units := utf16.Encode([]rune(s))
	b := make([]byte, len(units)*2)
	for i, u := range units {
		binary.LittleEndian.PutUint16(b[i*2:], u)
	}
	return b
}

// pbkdf2HMACSHA512 derives the key-encrypting key for format version 3.
func pbkdf2HMACSHA512(password string, salt []byte, iterations, keyLen int) []byte {
	prf := hmac.New(sha512.New, []byte(password))
	hashLen := prf.Size()
	numBlocks := (keyLen + hashLen - 1) / hashLen

	dk := make([]byte, 0, numBlocks*hashLen)
	blockIndex := make([]byte, 4)
	for block := 1; block <= numBlocks; block++ {
		binary.BigEndian.PutUint32(blockIndex, uint32(block))

		prf.Reset()
		prf.Write(salt)
		prf.Write(blockIndex)
		u := prf.Sum(nil)

		t := make([]byte, len(u))
		copy(t, u)
		for i := 1; i < iterations; i++ {
			prf.Reset()
			prf.Write(u)
			u = prf.Sum(nil)
			for j := range t {
				t[j] ^= u[j]
			}
		}
		dk = append(dk, t...)
	}
	return dk[:keyLen]
}

func unpadPKCS7(data []byte) ([]byte, error) {
	if len(data) == 0 {
		return nil, fmt.Errorf("corrupted file: empty ciphertext")
	}
	pad := int(data[len(data)-1])
	if pad == 0 || pad > blockSize || pad > len(data) {
		return nil, fmt.Errorf("corrupted file: invalid PKCS#7 padding")
	}
	for _, b := range data[len(data)-pad:] {
		if int(b) != pad {
			return nil, fmt.Errorf("corrupted file: invalid PKCS#7 padding")
		}
	}
	return data[:len(data)-pad], nil
}

func computeHMAC(key, data []byte) []byte {
	mac := hmac.New(sha256.New, key)
	mac.Write(data)
	return mac.Sum(nil)
}

func validHMAC(key, data, expected []byte) bool {
	return subtle.ConstantTimeCompare(computeHMAC(key, data), expected) == 1
}

func cbcDecrypt(key, iv, ciphertext []byte) ([]byte, error) {
	block, err := aes.NewCipher(key)
	if err != nil {
		return nil, err
	}
	if len(ciphertext)%blockSize != 0 {
		return nil, fmt.Errorf("ciphertext is not a multiple of the block size")
	}
	plaintext := make([]byte, len(ciphertext))
	cipher.NewCBCDecrypter(block, iv).CryptBlocks(plaintext, ciphertext)
	return plaintext, nil
}

func cbcEncrypt(key, iv, plaintext []byte) ([]byte, error) {
	block, err := aes.NewCipher(key)
	if err != nil {
		return nil, err
	}
	ciphertext := make([]byte, len(plaintext))
	cipher.NewCBCEncrypter(block, iv).CryptBlocks(ciphertext, plaintext)
	return ciphertext, nil
}

func padPKCS7(data []byte) []byte {
	pad := blockSize - len(data)%blockSize
	padded := make([]byte, len(data)+pad)
	copy(padded, data)
	for i := len(data); i < len(padded); i++ {
		padded[i] = byte(pad)
	}
	return padded
}

func randomBytes(n int) ([]byte, error) {
	b := make([]byte, n)
	if _, err := rand.Read(b); err != nil {
		return nil, err
	}
	return b, nil
}

type byteReader struct {
	data []byte
	pos  int
}

func (r *byteReader) take(n int) ([]byte, error) {
	if r.pos+n > len(r.data) {
		return nil, io.ErrUnexpectedEOF
	}
	b := r.data[r.pos : r.pos+n]
	r.pos += n
	return b, nil
}
