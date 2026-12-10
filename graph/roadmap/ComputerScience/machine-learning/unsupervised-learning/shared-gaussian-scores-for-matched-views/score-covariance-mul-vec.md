# The score cancels the covariance

For every feature vector `v`,
`score(Σv) = Wᵀv`: in the score map `x ↦ WᵀΣ⁻¹x`, the inverse cancels `Σ = WWᵀ + diag(ψ)` since
`ψᵢ > 0`. The loading matrix need not have full rank.
