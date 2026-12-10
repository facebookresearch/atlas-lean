# Coefficients of the linearisation, for a subsystem

For a set `B` of sites (a subsystem,
whose links are `innerCuts B`), crossover probabilities `ρ` and sets `G ⊆ K` of links,
`linCoeffIn ρ B G K = ∑_{G ⊆ H ⊆ K} (-1)^{|H \ G|} ∏_C (1 - ∑_{k ∈ I_C \ K} ρ_k)`, the product
running over the blocks `C` into which `H` cuts `B` and `I_C = innerCuts C`. For `B` all sites
this is `linCoeff ρ G K`.
