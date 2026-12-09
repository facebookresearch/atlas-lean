# Truncated Precision

For `k : ℕ`, weights `w : Fin p → ℝ` and vectors `u i ∈ ℝᵖ`, the `p × p` matrix
`∑_{i < k} (w i)⁻¹ u i (u i)ᵀ` over the indices `i : Fin p` with `i < k` (with `0⁻¹ = 0`). For an
orthonormal eigenbasis `u` of a reference LD matrix with eigenvalues `w` in decreasing order, it is
the pseudoinverse obtained by retaining the first `min(k,p)` eigendirections and inverting their
nonzero eigenvalues.
