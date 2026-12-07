# The local irreproducible discovery rate

For `ρ ≠ 1`, the local rate of finding `i`, with
latent pair `(u, v) = (z i 0, z i 1)`, is

`π₀ h₀(u, v) / (π₀ h₀(u, v) + π₁ h₁(u, v))`,

where `π₀ = 1 - π₁`, `h₀(u, v) = exp(-(u² + v²) / 2) / (2π)` is the standard bivariate normal
density and

`h₁(u, v) = exp(-((u - μ)² - 2ρ(u - μ)(v - μ) + (v - μ)²) / (2σ²(1 - ρ²))) / (2πσ²√(1 - ρ²))`

the bivariate normal density with means `μ`, variances `σ²` and correlation `ρ`. (When `σ = 0` or
`|ρ| ≥ 1` the second expression is `0`, by the conventions `√t = 0` for `t < 0` and `t / 0 = 0`.)
