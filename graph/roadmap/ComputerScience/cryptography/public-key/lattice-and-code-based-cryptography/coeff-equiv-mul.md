# Product formula in the negacyclic ring

Let `R` be a commutative ring and `n ≥ 1`, and write
`a_i`, `b_j` and `c_k` for the coefficients (`coeffEquiv R n`) of `a`, `b` and `c = a * b` in
`R[X]/(X^n + 1)`. Since `X^n = -1`, for every `0 ≤ k < n`,
`c_k = ∑_{i + j = k} a_i b_j - ∑_{i + j = k + n} a_i b_j`, where `i` and `j` range over
`0, …, n - 1`.

## Sources

- C. Peikert, *A Decade of Lattice Cryptography*, 2016, §4.3.2 (multiplication by a fixed ring element is `ℤ`-linear on coefficient vectors, given by a square matrix).
