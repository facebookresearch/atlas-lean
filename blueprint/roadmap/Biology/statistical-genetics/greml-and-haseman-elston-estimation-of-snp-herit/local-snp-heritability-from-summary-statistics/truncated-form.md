# Truncated Form

For `k : ℕ`, weights `w : Fin p → ℝ` and vectors `u i, b ∈ ℝᵖ`, the sum
`∑_{i < k} (u i ⬝ b)² / w i` over the indices `i : Fin p` with `i < k` (all `p` indices when
`k ≥ p`; a term with `w i = 0` is `0`). In Shi, Kichaev and Pasaniuc’s reference-panel setting, take
the leading `k` positive eigenvalues in decreasing order, their corresponding orthonormal
eigenvectors, and `b` the marginal GWAS effects. The sum is their truncated quadratic form
`g(β̂, k)`.
