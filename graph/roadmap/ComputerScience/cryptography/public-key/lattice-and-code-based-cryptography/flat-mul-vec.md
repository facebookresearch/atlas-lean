# Module matrices over the negacyclic ring

Let `R` be a commutative ring and `n ≥ 1`. A
`d × k` matrix `A` over `R[X]/(X^n + 1)` acts on `z ∈ (R[X]/(X^n + 1))^k` by
`(A z)_i = ∑_j A_ij z_j` (`Matrix.mulVec`). Replacing every entry `A_ij` by its negacyclic
rotation matrix `rot (A_ij)`, the `n × n` matrix over `R` whose `t`-th column is the coefficient
vector of `X^t A_ij`, gives the `d n × k n` matrix `blockRot A` over `R`, and the coefficient
flattening `flat z ∈ R^(k n)` concatenates the coefficient vectors of `z_0, …, z_(k-1)`; in both,
coefficient `s` of block `i` sits at index `n i + s`. Then `flat (A z) = blockRot A (flat z)`. For
`R = ℤ_q` this expands a module matrix over `R_q = ℤ_q[X]/(X^n + 1)` to a matrix over `ℤ_q`.

## Sources

- C. Peikert, *A Decade of Lattice Cryptography*, 2016, §4.3.2 (the case `d = 1`: a ring-SIS instance `(a_1, …, a_m)` corresponds to the structured SIS instance `[A_(a_1) | ⋯ | A_(a_m)]`).
