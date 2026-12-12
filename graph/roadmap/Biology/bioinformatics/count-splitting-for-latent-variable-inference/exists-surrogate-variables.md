# Surrogate variables

**Surrogate variables** (Leek and Storey 2007). For any vectors `g 0, …, g (L - 1)` of `ℝⁿ`,
the effects of `L` unmodeled factors across `n` arrays, and coefficients `γ ℓ i` for the genes
`i : Fin m`, there are `K ≤ L` orthonormal, hence mutually orthogonal, vectors
`h 0, …, h (K - 1)` of `ℝⁿ` and coefficients `lam k i` (the `λ_{ki}` of the source) with

`∑ ℓ, γ ℓ i * g ℓ j = ∑ k, lam k i * h k j` for all `i` and `j`.

Also `K ≤ n`, as orthonormal vectors of `ℝⁿ` number at most `n`. One choice of the `h k` is the
right singular vectors with nonzero singular values of the `m × n` matrix with entries
`∑ ℓ, γ ℓ i * g ℓ j` (`surrogateVariables_of_svd`).

Proof: take that choice, for a real singular value decomposition of the matrix.
