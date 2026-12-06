# Backward equations of the drug-sanctuary branching process

For parameters in the
ranges of `Params.IsValid` (`β_j, α_j ≥ 0`, `D_j ≥ 0` with `D_0 < D_1`, `IC₅₀ > 0`, `ρ > 1`,
`m > 0`, `0 ≤ s < 1`, `v ≥ 0`, `0 ≤ u ≤ 1`) and dummy variables `x ∈ [0, 1]⁴`, the generating
functions `t ↦ (F_k(X; t))_k` of the lineages of one cell solve the backward equations from `x`
on `[0, ∞)`: they equal `x` at `t = 0`, are continuous on `[0, ∞)` and have right derivative
`backwardField P (F t)` at every `t ≥ 0`.

## Sources

- F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015), e1004142, Materials and Methods, "Generating function approach", Eq. (4) and the initial condition `F_{ij}(X; 0) = x_{ij}`; S1 Text, section "Analysis", Eqs. (2)-(4).
