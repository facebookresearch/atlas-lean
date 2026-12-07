# Population least squares with several predictors

Let `Y` and `X i`, for `i` in a finite
type `ι`, be square-integrable real random variables under the probability measure `μ`, and let
`β : ι → ℝ` make the residual `Y - ∑ i, β i * X i` uncorrelated with every `X i`. Among all pairs
`(a, b)` of an intercept `a : ℝ` and slopes `b : ι → ℝ`, the expected squared residual
`∫ ω, (Y ω - a - ∑ i, b i * X i ω) ^ 2 ∂μ` is minimized exactly at the pairs for which the
combination `∑ i, (b i - β i) * X i` has variance zero and `a = μ[Y] - ∑ i, b i * μ[X i]`. In
particular `(μ[Y] - ∑ i, β i * μ[X i], β)` is a minimizer.
