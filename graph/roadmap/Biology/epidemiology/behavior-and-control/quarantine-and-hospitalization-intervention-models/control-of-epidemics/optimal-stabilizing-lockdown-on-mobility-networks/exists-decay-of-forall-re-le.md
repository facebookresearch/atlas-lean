# Decay-rate certificate for the network SIS model

Let `A` be an irreducible mixing matrix on
a nonempty finite index type (its entries are nonnegative and every location reaches every location
along a path of positive length through positive entries), let `β ≥ 0` be the transmission rate and
`γ ≥ 0` the recovery rate, and suppose every complex eigenvalue `μ` of `β A - γ I` has `Re μ ≤ -α`,
that is, `λ_max(β A - γ I) ≤ -α`. Then there are a real `r` and a vector `v` with positive entries
such that `vᵀ (β A - γ I) = r vᵀ` and every complex eigenvalue `μ` of `β A - γ I` has `Re μ ≤ r`
(`v` is the left Perron eigenvector and `r = λ_max`), and every solution `x` of the network SIS
model `x_i' = (1 - x_i) ∑_j β a_ij x_j - γ x_i` on `[0, ∞)` with `x(0) ∈ [0, 1]ⁿ` satisfies
`v ⬝ x(t) ≤ e^{-α (t - t₀)} (v ⬝ x(t₀))` for all `0 ≤ t₀ ≤ t`.

## Sources

- Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control", arXiv:2010.12923v4 (2022), Supplementary Information, Section 4.3, Proposition 4.1 (first part) for the model (4.4), with Lemma 4.3 for the Perron eigenvector.
