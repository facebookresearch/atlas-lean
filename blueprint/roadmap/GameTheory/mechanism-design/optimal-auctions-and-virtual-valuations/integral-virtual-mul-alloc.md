# Quantile integral as an expectation over all quantiles

For regular probability laws on
`[0, ∞)` and an allocation with measurable coordinates and values in `[0, 1]`,
`∫_{(0, 1]} φ_i (q) Q_i (V_i q) dq = E [φ_i (u_i) p (V u) i]`, where
`Q_i = interimAlloc (Measure.pi ν) p i` and `V_i = quantilePrice (ν i)`; the integrand on the
right is integrable. Feasibility `∑ i, p t i ≤ 1` is not used. Fubini is applied to
`(u, q) ↦ φ_i (q) p (update (V u) i (V_i q)) i`, which is integrable on the product because `φ_i`
is integrable and the allocation is bounded and jointly measurable.
