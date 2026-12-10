# The local rate is the posterior probability of irreproducibility

Let `π₁ ∈ [0, 1]`,
`σ ≠ 0` and `ρ ∈ (-1, 1]`, and let `P` be the joint law of the label `K` and the latent pair `z`
of a finding under the copula mixture model: `K = 0` with probability `π₀ = 1 - π₁` and then
`z ~ N((0, 0), I₂)`, and `K = 1` with probability `π₁` and then
`z ~ N((μ, μ), σ² [[1, ρ], [ρ, 1]])`. Then for every measurable set `B` of latent pairs,

`P(K = 0, z ∈ B) = ∫_B idr dP_z`,

where `P_z` is the law of `z` and `idr x = irreproducibleDiscoveryRate π₁ μ σ ρ id {x}`: the local
rate is a version of the conditional probability that `K = 0` given `z`.
