# Network SIS decay along a nonnegative left eigenvector

Let `A` be a mixing matrix with
nonnegative entries on a finite index type, `β ≥ 0` a transmission rate and `γ ≥ 0` a recovery rate.
Let `v` have nonnegative entries with `vᵀ (β A - γ I) = r vᵀ`, and let `r ≤ -α`. Then every solution
`x` of the network SIS model `x_i' = (1 - x_i) ∑_j β a_ij x_j - γ x_i` on `[0, ∞)` (the system
`LevinsNetwork.IsSolution (β • A) (fun _ => γ)`) with `x(0) ∈ [0, 1]ⁿ` satisfies
`v ⬝ x(t) ≤ e^{-α (t - t₀)} (v ⬝ x(t₀))` for all `0 ≤ t₀ ≤ t`.

## Sources

- Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control", arXiv:2010.12923v4 (2022), Supplementary Information, Section 4.3, proof of Proposition 4.1 for the model (4.4).
