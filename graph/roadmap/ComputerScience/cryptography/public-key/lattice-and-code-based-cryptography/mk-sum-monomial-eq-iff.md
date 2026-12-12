# Coefficient vectors in the negacyclic ring

Let `R` be a commutative ring and `n ≥ 1`. An
element `a` of `R[X]/(X^n + 1)` is the class of `∑_{i<n} c_i X^i`, for `c : Fin n → R`, exactly
when `c` is the coefficient vector `coeffEquiv R n a` of `a`. So every element has exactly one
representative `∑_{i<n} a_i X^i`, and the `R`-linear equivalence
`coeffEquiv R n : R[X]/(X^n + 1) ≃ₗ[R] (Fin n → R)` identifies it with its coefficient vector
`(a_0, …, a_{n-1}) ∈ R^n`.

## Sources

- V. Lyubashevsky, C. Peikert and O. Regev, *On Ideal Lattices and Learning with Errors over Rings*, EUROCRYPT 2010, §1.1, and its full version (2013), §1.1 (elements of `ℤ[x]/(x^n + 1)` and `ℤ_q[x]/(x^n + 1)` represented by polynomials of degree less than `n`); C. Peikert, *A Decade of Lattice Cryptography*, 2016, §4.3.1–§4.3.2 (canonical representatives of degree less than `n`, and the additive isomorphism with `ℤ^n` that a `ℤ`-basis gives).
