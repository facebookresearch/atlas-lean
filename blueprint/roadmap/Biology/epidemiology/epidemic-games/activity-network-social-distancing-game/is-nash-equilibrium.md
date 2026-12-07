# Nash equilibrium of the activity-network distancing game

For contact values `α` and a
connectivity matrix `A` on a finite set `ι` of activities, a strategy `x`, a point of the
standard simplex `S` (`Convexity.StdSimplex ℝ ι`: frequencies `x i ≥ 0` of participation in the
activities, with sum `1`), is a (symmetric) Nash equilibrium when every strategy `y` makes at
least as many contacts against the population strategy `x` as `x` itself:
`xᵀ A^α x ≤ yᵀ A^α x` for all `y ∈ S`, where `A^α` is `weightedConnectivity α A` and the
contacts of `y` against `x` are `yᵀ A^α x = y ⬝ᵥ (A^α *ᵥ x)`. The definition takes any real `α`
and `A`. Compare `MathlibExt.GameTheory.LemkeHowsonWanted.IsSymmetricBimatrixNash` (payoff matrix
`-A^α`) and `MathlibExt.GameTheory.MeanFieldEquilibrium.IsMeanFieldEquilibrium` (cost
`m ↦ A^α *ᵥ m`).

## Sources

- Z. Wu, "Social distancing is a social dilemma game played by every individual against his/her population", PLoS ONE 16 (2021) e0255543, Methods, "Analysis general" (the contacts `π(x, y) = xᵀ A^α y` and the equilibrium condition `π(x*, x*) ≤ π(x, x*)` for all `x ∈ S`).
