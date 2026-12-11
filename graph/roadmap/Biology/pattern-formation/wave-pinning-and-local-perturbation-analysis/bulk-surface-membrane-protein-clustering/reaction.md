# Reaction

Surface reaction terms, used with `3 ≤ N` (`f` is `bindingFlux`): for the monomer
`f − 2 k_m a₁² + 2 k₂ a₂ − k_g a₁ ∑_{l=2}^{N-1} a_l + ∑_{l=3}^{N} k_l a_l`; for the dimer
`k_m a₁² − k_g a₁ a₂ − k₂ a₂ + k₃ a₃`; for `3 ≤ j ≤ N - 1`
`k_g a₁ a_{j-1} − k_g a₁ a_j − k_j a_j + k_{j+1} a_{j+1}`; for the largest oligomer
`k_g a₁ a_{N-1} − k_N a_N`.
