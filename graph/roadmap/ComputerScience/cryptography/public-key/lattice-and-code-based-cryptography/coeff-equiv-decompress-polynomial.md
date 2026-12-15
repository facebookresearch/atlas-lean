# ML-KEM decompression to negacyclic coefficient vectors

For nonzero `q`, `n ≥ 1`, natural
width `d` and `a : Fin n → ZMod (2 ^ d)`, the coefficient vector
`NegacyclicRing.coeffEquiv (ZMod q) n` of the element `decompressPolynomial d a` of
`ℤ_q[X]/(X^n + 1)` is the scalar decompression map `(coefficientCompression q d).2` applied to each
entry of `a`.

## Sources

- National Institute of Standards and Technology, FIPS 203 (2024), §2.4.4, Eqs. (2.4)–(2.5) (an element of `R_q` is represented by the array of its coefficients), §2.4.8 (an algorithm applied to an array acts on each entry) and §4.2.1, Eq. (4.8) (`Decompress_d`), at `q = 3329`, `n = 256` and `d < 12`.
