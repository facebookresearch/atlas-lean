# At Risk Covariate Law

The law of the covariate vector `X` in the at-risk population at age `a`: the pushforward
`Measure.map X (atRiskMeasure ν τ a)` of `ν` conditioned on `{ω | a < τ ω}`; when `X` is not
almost everywhere measurable under that law, `Measure.map` gives the zero measure if the law
is zero and otherwise a point mass at an arbitrary point.
