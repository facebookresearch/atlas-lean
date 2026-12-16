# Rotation matrices of the negacyclic ring

Let `R` be a commutative ring and `n ≥ 1`. For
`a` and `b` in `R[X]/(X^n + 1)`, the coefficient vector of `a * b` is `rot(a) b`: the negacyclic
rotation matrix `rot a` of `a`, an `n × n` matrix over `R`, times the coefficient vector of `b`
(`coeffEquiv R n`). The `j`-th column of `rot a` is the coefficient vector of `X^j a`, for
`0 ≤ j < n`.

## Sources

- C. Peikert, *A Decade of Lattice Cryptography*, 2016, §4.3.2 (multiplication by a fixed ring element `a` is represented by a square matrix acting on coefficient vectors).
