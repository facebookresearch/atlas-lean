# The latent marginal distribution

For `π₁ ∈ [0, 1]`, `σ > 0` and `|ρ| ≤ 1`, each latent
coordinate `z r` of the mixture `π₀ N((0, 0), I₂) + π₁ N((μ, μ), σ² [[1, ρ], [ρ, 1]])` has
distribution function

`G(t) = π₀ Φ(t) + π₁ Φ((t - μ) / σ)`,

where `π₀ = 1 - π₁` and `Φ` is the standard normal distribution function. The source's (2.5b)
prints a factor `1 / σ` in front of `Φ((t - μ) / σ)`; that factor belongs to the density of `G`,
not to its distribution function, which is the one stated here.
