# Secure key derivation for a source with side information

For each security parameter
`n`, `source n` is the joint law of a secret `s` and side information `z`, and `H n` outputs
`ℓ n` bits. Security means that `(z, H n s)` and `(z, U)` are computationally
indistinguishable, where `U` is uniform on `ℓ n` bits and independent of `z`.

`Admissible` specifies the intended probabilistic polynomial-time distinguisher families,
including their input encodings; it must bound computation, not merely oracle queries.
Distinguishers are randomized kernels, and their distinguishing advantage must eventually
be at most every inverse power of the security parameter. No independence between `s` and
`z` is assumed. Exact uniformity, as in `DHSecurity.IsUniformKDF`, is a stronger condition
for a uniform secret without correlated side information.

## Sources

- H. Krawczyk, "Cryptographic Extraction and Key Derivation: The HKDF Scheme", Advances in Cryptology – CRYPTO 2010, LNCS 6223, Definitions 6 and 7.
