# Penalized cost `J_ε`

For `ε > 0`,
`J_ε(y, u) = J(y, u) + ε⁻¹ (∫_{(0, T)} f₁(s) + ∫_{(t₀, T)} f₂(s))` with the concentration
`s = drugConcentration M₀ u`, the ceiling penalty `f₁(s) = (s - s₊)₊²` and the floor penalty
`f₂(s) = (s₋ - s)₊²` (`DrugWindowConcentration.windowPenalty`).

## Sources

- A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an anti-tumor therapy model*, arXiv:2407.08345 (2024), Section 4, Problem (P_ε), https://doi.org/10.48550/arXiv.2407.08345.
