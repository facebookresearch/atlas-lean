# Population least-squares slope and intercept

Let `X` (response) and `Y` (predictor) be
square-integrable real random variables under the probability measure `μ`, with `Var[Y; μ] > 0`.
Among all real pairs `(a, b)` of intercept and slope, the expected squared residual
`∫ ω, (X ω - a - b * Y ω) ^ 2 ∂μ` is minimized exactly at `b = cov[X, Y; μ] / Var[Y; μ]`
and `a = μ[X] - b * μ[Y]`. The positive variance excludes division by zero. See the statement
of *Beta is the least-squares slope* in the ATLAS roadmap.
