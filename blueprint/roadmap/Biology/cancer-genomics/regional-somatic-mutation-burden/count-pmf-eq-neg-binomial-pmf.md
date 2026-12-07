# The marginal law of the count is negative binomial

For `μ, σsq > 0`, `C ≥ 0` and `p ≥ 0`
on `I`, the count of `countPMF`, Poisson with exposure `C ∑_{i ∈ I} p i` given the rate, has law
`NB(α, 1 / (1 + C θ ∑_{i ∈ I} p i))`, with shape `α = μ² / σsq` and scale `θ = σsq / μ`:
`P(N = k) = α⁽ᵏ⁾ / k! · q ^ α (1 - q) ^ k` at `q = 1 / (1 + C θ ∑_{i ∈ I} p i)`.
