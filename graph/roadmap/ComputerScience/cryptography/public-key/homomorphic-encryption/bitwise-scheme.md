# Bit-by-bit encryption of words

For a public-key scheme `S` with message space `Bool`
and a word length `ℓ`, the scheme with messages `Fin ℓ → Bool` and ciphertexts `Fin ℓ → C`. Key
generation is that of `S`. A word is encrypted by encrypting each of its bits with `S`,
independently and under the same public key. A ciphertext is decrypted coordinatewise with `S`,
and rejected when some coordinate is rejected.

## Sources

- C. Gentry, *A Fully Homomorphic Encryption Scheme*, PhD thesis, Stanford University, 2009, proof of Theorem 4.2.3 (p. 50), the scheme that encrypts by invoking the underlying encryption once for each plaintext element and concatenating the results.
