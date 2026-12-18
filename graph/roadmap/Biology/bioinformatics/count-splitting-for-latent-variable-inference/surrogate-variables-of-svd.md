# Surrogate variables from a singular value decomposition

**Surrogate variables from a singular value decomposition** (Leek and Storey 2007). Let
`U Σ Vᵀ` decompose the `m × n` heterogeneity matrix with entries `∑ ℓ, γ ℓ i * g ℓ j`, where `U`
and `V` are orthogonal and `Σ` is the `m × n` matrix with `Σ i j = σ j` if `i = j` and `0`
otherwise, and `σ j = 0` for `j ≥ m`, as in a real singular value decomposition. The right
singular vectors with nonzero singular values are the columns `V · k` of `V` with `σ k ≠ 0`.
They number at most `L`, they are orthonormal, hence mutually orthogonal, and with the
coefficients `(U Σ) i k`

`∑ ℓ, γ ℓ i * g ℓ j = ∑ k, (U Σ) i k * V j k` for all `i` and `j`,

the sum running over the `k` with `σ k ≠ 0`. The signs of the `σ k` play no role.
