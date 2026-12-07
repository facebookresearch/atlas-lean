# Affinity Loss exact of ne zero

On `n` measured affinities `b i` and positive predicted variances, the affinity loss is
`∑ᵢ ((b i - μ_θ(x i)) ^ 2 / σ²_θ(x i) + log σ²_θ(x i)) / 2 + n log (2π) / 2`: the
precision-weighted squared residuals and the log-variances, plus a constant that does not depend
on `θ`.
