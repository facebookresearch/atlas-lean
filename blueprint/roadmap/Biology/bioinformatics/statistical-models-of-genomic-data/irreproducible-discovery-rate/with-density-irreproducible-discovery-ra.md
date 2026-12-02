# Bayes' rule for the copula mixture model

For `π₁ ∈ [0, 1]`, `σ ≠ 0` and `ρ ∈ (-1, 1]`,
the irreproducible part `π₀ N((0, 0), I₂)` of the latent mixture
`π₀ N((0, 0), I₂) + π₁ N((μ, μ), σ² [[1, ρ], [ρ, 1]])` has density `idr` with respect to the
mixture, where `idr x = irreproducibleDiscoveryRate π₁ μ σ ρ id {x}` is the local rate of a finding
with latent pair `x`.
