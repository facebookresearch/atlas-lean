# The `(0, ∞)` loss of an integrable score

Let `ω` and `δ` be reals with `ω ≥ 0` and
`δ ≥ 0`, and suppose `p(y = 0, s = 0) = P.labelProb 0 0 > 0`. For every `P.ref`-almost everywhere
measurable score `K : X → ℝ` with `K ≥ 0` `P.ref`-almost everywhere and `x ↦ K x * P.dens x 0 0`
integrable, `P.extendedPopulationLoss ω δ K = ENNReal.ofReal (P.populationLoss ω δ K)`.

This is derived here, not the source's.
