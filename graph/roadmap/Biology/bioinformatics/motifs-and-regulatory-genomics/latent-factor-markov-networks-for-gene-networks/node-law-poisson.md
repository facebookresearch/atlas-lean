# Poisson node laws of the latent-factor model

Let `V` be a finite set of genes,
`θ : V → ℝ`, `U : Matrix (Fin r) V ℝ`, `W : Matrix (Fin r) (Fin r) ℝ`, `s` a gene and `x : V → ℕ`
counts, and let `μ = exp(θ_s + ∑_{t ≠ s} θ_st x_t)` with `θ_st = u_sᵀ Wᵀ W u_t`. The model's node
law of `X_s` (`nodeLaw`) is a probability measure on `ℕ` with `P(X_s = k) = μ^k e^{-μ} / k!` for
every `k`, and its mean is `μ`.

## Sources

- M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse distributions", *Bioinformatics* 31(12) (2015), i230–i239, Section 3.3: the node law of Eq. (6) and the univariate Poisson mass function `P(X = x) = λ^x exp(−λ)/x!`, with `λ = exp(θ_s + ∑_{t ≠ s} θ_st X_t)`, given before Eq. (7). That the mean of `Po(μ)` is `μ` is `ProbabilityTheory.integral_natCast_poissonMeasure`.
