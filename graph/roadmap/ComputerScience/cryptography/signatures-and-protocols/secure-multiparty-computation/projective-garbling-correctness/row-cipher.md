# Dual-key row cipher

For two ordered key payloads there is a deterministic encryption
of a wire label and a decryption of a ciphertext. Decrypting an encryption with those same
keys must recover the label. No behaviour is prescribed for a different key pair.

## Sources

- derived here; compare the dual-key ciphers of M. Bellare, V. T. Hoang and P. Rogaway, *Foundations of Garbled Circuits*, [full version of 1 October 2012 (ePrint 2012/265)](https://eprint.iacr.org/2012/265), §5, which are tweakable permutations.
