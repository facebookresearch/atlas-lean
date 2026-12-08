# Every square matrix over a field is `L · D · L'` with at most `N²` transvections

Let `𝕜` be
a field and `n` a finite type of cardinality `N`. Every matrix `M : Matrix n n 𝕜` is a product
`M = t₁ ⋯ tₖ * diagonal D * t'₁ ⋯ t'ₗ`, where `D : n → 𝕜` gives a diagonal matrix and each
`tᵢ` and `t'ⱼ` is a transvection, the identity matrix plus one entry `c ∈ 𝕜` at an off-diagonal
position, with at most `N²` transvections in all: `k + l ≤ N²`.

## Sources

- derived here, by counting the transvections in the proof of Mathlib's `Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec`, which states the factorization without a count.
