# The likelihood ratio statistic at the estimates

For compatible data and groupings
`g₀`, `g₁`, if `θ̂₀` maximizes the log-likelihood over `hypothesis g₀` and `θ̂₁` over
`hypothesis g₁` (each in its hypothesis), then

`lrtStatistic = 2 ∑_c n c (log μ̂₁ c - log μ̂₀ c)`,

where `μ̂₀`, `μ̂₁` are the fitted cell means: both fits reproduce the class totals, so the total
fitted means cancel. A cell without mutations contributes `0`.

## Sources

- I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21 (PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection".
