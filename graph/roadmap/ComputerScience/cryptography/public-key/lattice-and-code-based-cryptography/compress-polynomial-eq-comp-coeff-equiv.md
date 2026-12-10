# ML-KEM compression of negacyclic coefficient vectors

For nonzero `q`, `n ≥ 1` and natural
width `d`, compressing `f ∈ ℤ_q[X]/(X^n + 1)` with `compressPolynomial` applies the scalar
compression map `(coefficientCompression q d).1` to each entry of the coefficient vector
`NegacyclicRing.coeffEquiv (ZMod q) n f` of `f`.

## Sources

- National Institute of Standards and Technology, FIPS 203 (2024), §2.4.4, Eqs. (2.4)–(2.5) (an element of `R_q` is represented by the array of its coefficients), §2.4.8, Eq. (2.15) (`Compress_d` applied to an array acts on each entry) and §4.2.1, Eq. (4.7) (`Compress_d`), at `q = 3329`, `n = 256` and `d < 12`.
