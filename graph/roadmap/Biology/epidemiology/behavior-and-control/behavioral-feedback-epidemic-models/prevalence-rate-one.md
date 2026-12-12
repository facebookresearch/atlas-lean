# With every link density `1`, the multigroup adaptive NIMFA prevalence equations are the static NIMFA system

**With every link density `1`, the multigroup adaptive NIMFA prevalence equations are the
static NIMFA system.** Let `p` be parameters of the model (`Params`). For all prevalences `y` and
every community `i`, the prevalence right-hand side at link densities `z_ij = 1`,
`-δ_i y_i + (1 - y_i) ∑_j β_ij y_j`, is the right-hand side `LevinsNetwork.field β δ y i` of the
static NIMFA (Lajmanovich–Yorke) system.

This is our derivation, not a statement of the source. M. A. Achterberg, M. Sensi and S. Sottile,
Chaos 35 (2025) 033127 (numbering of arXiv:2407.17639v3), remark that the standard NIMFA model
with link weights `z_ij(0)` is recovered when every `ζ_ij = ξ_ij = 0` (Section 2).
