# Density

The oriented budding-process likelihood for parameters `lam`, `μ`, `ψ`, `ρ`, origin time
`x₀` and tree `T`, with `rᵢ = T.ranges i`:
`ψ ^ fossilCount T / (lam * (1 - noSampleProbability lam μ ψ ρ x₀)) *
  ∏ i, lam * terminalFactor μ ρ rᵢ * extendedRangeFactor lam μ ψ ρ dᵢ oᵢ *
    ancestralBranchFactor lam μ ψ ρ oᵢ bᵢ`,
assembled from its backward-equation transitions, terminal events and one `ψ` per fossil.
Dividing by `1 - noSampleProbability lam μ ψ ρ x₀` conditions on at least one sample.
The product's founding `lam` is cancelled because the origin is not a speciation event.
Fossil coordinates have their temporal ordering retained.
