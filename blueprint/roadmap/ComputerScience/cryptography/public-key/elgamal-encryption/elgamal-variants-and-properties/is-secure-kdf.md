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

Krawczyk's Definition 6 also requires the source to be efficiently samplable, and his
Definition 7 gives the attacker both the side information and the salt, allows a bounded number
of adaptive queries at other contexts, and bounds its success in guessing a hidden bit. This
definition keeps one fixed-length challenge with no query interface, for an arbitrary source law.

## Sources

- H. Krawczyk, "Cryptographic Extraction and Key Derivation: The HKDF Scheme", Advances in Cryptology – CRYPTO 2010, LNCS 6223, Definitions 6 and 7.
