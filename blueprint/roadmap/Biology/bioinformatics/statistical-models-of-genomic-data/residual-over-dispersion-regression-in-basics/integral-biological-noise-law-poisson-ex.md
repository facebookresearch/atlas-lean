# Integrating out the biological effect gives a negative binomial likelihood

For
over-dispersion `δ > 0`, a Poisson mean factor `c ≥ 0` (in BASiCS `c = φ_j ν_j μ_i`) and a count
`k`, the Poisson likelihood `P(k ∣ ρ) = e^{-c ρ} (c ρ)ᵏ / k!` integrated against
`ρ ∼ Gamma(1/δ, 1/δ)` is the negative binomial mass with size `1/δ` and mean `c`:
`∫ P(k ∣ ρ) dGamma(1/δ, 1/δ)(ρ) = NB(k; 1/δ, c)`.
