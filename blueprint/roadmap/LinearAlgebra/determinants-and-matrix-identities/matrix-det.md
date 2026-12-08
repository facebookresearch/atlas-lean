# The determinant of a matrix with differentiable entries is differentiable

Let `𝕜` be a
nontrivially normed field and `A : 𝕜 → Matrix n n 𝕜` a square matrix whose entries
`t ↦ A t i j` are all differentiable at `t₀`. Then `t ↦ det (A t)` is differentiable at `t₀`.

## Sources

- derived here from the permutation expansion of the determinant (`Matrix.det_apply`), a finite sum of products of entries; the counterpart of Mathlib's `Continuous.matrix_det`.
