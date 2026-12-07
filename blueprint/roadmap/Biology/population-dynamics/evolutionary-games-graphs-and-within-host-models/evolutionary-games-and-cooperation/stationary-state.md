# Public-goods diffusion equilibrium on a weighted graph

In the model of Allen, Gore and Nowak (2013, Eqs. (1) and (3)), cells sit at the vertices of a
finite type `V`, and `e : Matrix V V ℝ` holds the weights `e_ij = e i j`, the frequency of
diffusion from `i` to `j`. A state `s : V → ℝ` gives the production rate of each cell, `s_i = 1`
for a cooperator and `s_i = 0` for a defector in the source, and `lam` is the source's diffusion
parameter `λ`. The concentrations `ψ : V → ℝ` of the public good change at the rate
`ψ̇_i = s_i - ψ_i - λ ψ_i + λ ∑_j e_ji ψ_j` (`rate`).

`stationaryState e lam s` is the state at which this rate vanishes at every vertex, that is, at
which the stationary equations `(1 + λ) ψ_i = s_i + λ ∑_j e_ji ψ_j` hold for all `i`, when exactly
one state does, and `0` otherwise. The definition applies to every real matrix, number and state.

The retention fractions of a vertex `i` are read off the stationary state
`ψ = stationaryState e lam (Pi.single i 1)` of the state in which `i` is the only cooperator:
`φ₀ = ψ_i` (`retentionSelf`), the share of the good kept by its producer, and `φ₁ = ∑_j e_ij ψ_j`
(`retentionNeighbour`), the edge-weighted average share reaching a neighbour of the producer.

## Sources

- B. Allen, J. Gore and M. A. Nowak, "Spatial dilemmas of diffusible public goods", eLife 2 (2013), e01169, Eqs. (1) and (3) and the definitions of `φ₀` and `φ₁`.
