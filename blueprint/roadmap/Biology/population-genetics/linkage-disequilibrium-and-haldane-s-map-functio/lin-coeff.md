# Coefficients of the linearisation

For crossover probabilities `ρ` and sets `G`, `K` of
links, `z(G, K) = ∑_{G ⊆ H ⊆ K} (-1)^{|H \ G|} ∏_{C ∈ blocks H} (1 - ∑_{k ∈ I_C \ K} ρ_k)`
(`linCoeffIn` for all sites; `0` unless `G ⊆ K`).
