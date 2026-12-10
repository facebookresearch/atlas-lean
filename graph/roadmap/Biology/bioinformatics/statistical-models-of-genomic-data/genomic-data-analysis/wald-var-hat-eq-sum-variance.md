# The plug-in Wald variance as a sum of negative binomial variance formulas

For
`s_j > 0`, `μ ≥ 0` and `φ > 0`, an algebraic identity:
`waldVarHat s k c μ φ = (∑_{k(j) = c} v_j / s_j²) / n_c²`, where `v_j`, the second moment minus
the squared mean of the negative binomial law with size `1 / φ` and mean `μ s_j`, equals
`μ s_j + (μ s_j)² / φ⁻¹` (`variance_negBinomial`). It is an identity between these formulas and
involves no law of the counts.
