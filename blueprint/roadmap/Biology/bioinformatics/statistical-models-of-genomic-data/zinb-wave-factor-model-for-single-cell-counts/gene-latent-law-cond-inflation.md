# Posterior probability that an observed zero is an inflation zero

For `π ∈ [0, 1]`,
`θ > 0`, `ρ > 0`, `ℓ ≥ 0` and `μ = ℓ ρ`, conditioning the latent triple `(h, w, y)` on the
observed count `x = y 1[h = 0]` being `0` gives the inflation indicator `h = 1` (`true`)
probability `π / (π + (1 - π) (θ / (θ + μ)) ^ θ)`; the denominator is `P(x = 0)`.

## Sources

- Lopez, Regier, Cole, Jordan and Yosef, *Deep generative modeling for single-cell transcriptomics*, Nature Methods 15 (2018), 1053–1058, Online Methods, "The scVI probabilistic model", and Results (zero entries explained by the negative binomial component rather than the Bernoulli inflation).
