# Existence, uniqueness, remainder and mRNA-content correction of constrained least-squares deconvolution

**Existence, uniqueness, remainder and mRNA-content correction of constrained least-squares
deconvolution.** For the estimate and the correction of Finotello et al. 2019 (Methods,
"Deconvolution"), let `S` be a `G × C` signature matrix with nonnegative entries and `m` a
sample's expression on the `G` genes, let
`Δ = {F | (∀ c, 0 ≤ F c) ∧ ∑ c, F c ≤ 1}` and `‖S F - m‖₂² = ∑ g, ((S *ᵥ F) g - m g) ^ 2`, and
call `F̂` an estimate when `IsDeconvolutionEstimate S m F̂`. Then:

1. *Existence and uniqueness.* `Δ`, cut out by `C + 1` linear inequalities, is nonempty, compact
   and convex, and the quadratic objective `F ↦ ‖S F - m‖₂²` is convex, so an estimate exists. If
   `S` has full column rank, `S.rank = C`, the objective is strictly convex and the estimate is
   unique.
2. *Remainder.* For every estimate `F̂`, `f = ∑ c, F̂ c` lies in `[0, 1]`: it is the fraction of
   the signal explained by the modelled cell types, and `1 - f` is the estimated fraction of
   uncharacterized cells.
3. *mRNA-content correction.* Given mRNA contents `n c > 0`, set `F' c = F̂ c / n c` and, when
   `f' = ∑ c, F' c > 0`, `F'' c = F' c * f / f'`. Then `F'' c ≥ 0` and `∑ c, F'' c = f`, so the
   uncharacterized fraction `1 - f` is unchanged, and for any two types with `F̂ d > 0`,
   `F'' c / F'' d = (F̂ c / n c) / (F̂ d / n d)`: relative abundances among modelled types are
   mRNA-fraction ratios divided by mRNA-content ratios.

The source defines the estimate, the correction and the uncharacterized fraction
`1 - ∑ c, F'' c`; items 1 and 2 are standard facts of convex quadratic programming, and item 3 is
direct algebra.
