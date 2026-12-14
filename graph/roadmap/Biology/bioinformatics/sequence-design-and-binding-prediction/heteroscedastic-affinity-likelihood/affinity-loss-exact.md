# Affinity Loss exact

On measured affinities `b i`, the affinity loss is the sum of the real terms
`((b i - μ_θ(x i)) ^ 2 / σ²_θ(x i) + log (2π σ²_θ(x i))) / 2`, for any variances. Each term with
`σ²_θ(x i) ≠ 0` is the Gaussian negative log-likelihood of `b i`
(`affinityTerm_exact_eq_neg_log_gaussianPDFReal`); a term with `σ²_θ(x i) = 0` is `0` by Lean's
conventions, whatever the residual.
