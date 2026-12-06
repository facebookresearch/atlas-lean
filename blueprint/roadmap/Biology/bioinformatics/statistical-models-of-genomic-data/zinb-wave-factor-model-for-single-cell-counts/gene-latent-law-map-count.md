# Negative binomial component of the scVI hierarchy

For `π ∈ [0, 1]`, `θ > 0`, `ρ > 0`
and `ℓ ≥ 0`, integrating out the Gamma rate `w ∼ Gamma(shape θ, mean ρ)` of
`y ∣ w ∼ Poisson(ℓ w)` makes the count `y` of the latent triple `(h, w, y)` negative binomial
with size `θ` and mean `μ = ℓ ρ`:
`P(y = k) = Γ(k + θ) / (Γ(θ) k!) (θ / (θ + μ)) ^ θ (μ / (θ + μ)) ^ k` (`negBinomialMeasure`).
At `ℓ = 0` both sides are the point mass at `0`.

## Sources

- Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "The scVI probabilistic model" and "Fast inference via stochastic optimization" (integrating out `w_{ng}`).
