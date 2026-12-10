# Posterior second moment of the score

Let `Σ = WWᵀ + diag(ψ)`,
`A = WᵀΣ⁻¹` and `V = I − AW`. For almost every observed column `x`, the conditional law of `z`
given `x` has `E[zₖ zₗ | x] = Vₖₗ + (Ax)ₖ (Ax)ₗ`: the posterior covariance plus the product of
posterior means. This is the second half of equation (12) for one column.
