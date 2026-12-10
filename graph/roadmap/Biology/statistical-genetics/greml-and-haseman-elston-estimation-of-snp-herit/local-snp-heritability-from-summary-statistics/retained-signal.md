# Retained Signal

For `k : ℕ`, weights `w : Fin p → ℝ` and vectors `u i, β ∈ ℝᵖ`, the sum
`∑_{i < k} w i (u i ⬝ β)²` over the indices `i : Fin p` with `i < k`. In Shi, Kichaev and Pasaniuc’s
Equation 7, take the leading `k` positive reference-panel eigenvalues in decreasing order, their
corresponding orthonormal eigenvectors, and `β` the true effects. The sum is their signal term.
