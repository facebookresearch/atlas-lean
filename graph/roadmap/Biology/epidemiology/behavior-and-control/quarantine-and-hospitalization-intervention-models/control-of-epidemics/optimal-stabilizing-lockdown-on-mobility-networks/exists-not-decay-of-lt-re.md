# Converse of the decay-rate certificate

Let `A` be an irreducible mixing matrix on a
nonempty finite index type, let `β ≥ 0` be the transmission rate and `γ ≥ 0` the recovery rate, and
suppose some complex eigenvalue `μ` of `β A - γ I` has `Re μ > -α`, that is,
`λ_max(β A - γ I) > -α`. Then there is an initial state `x₀` with `0 < x₀ i ≤ 1` for every `i` such
that the network SIS model `x_i' = (1 - x_i) ∑_j β a_ij x_j - γ x_i` has a solution on `[0, ∞)`
starting at `x₀`, and for every such solution `x` and every vector `v` with positive entries there
is a time `t > 0` with `v ⬝ x(t) > e^{-α t} (v ⬝ x(0))`: no positive linear combination of the
`x_i(t)` decays at rate `α`.

## Sources

- Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control", arXiv:2010.12923v4 (2022), Supplementary Information, Section 4.3, Proposition 4.1 (converse part) for the model (4.4).
