# Exponential persistence strategy

The persistence strategy `I`: Mathlib's exponential law
`ProbabilityTheory.expMeasure` with rate `v⁻¹`. For `v > 0` it is a probability law
(`ProbabilityTheory.isProbabilityMeasure_expMeasure`) with density `(1/v) e^{-x/v}` for `x ≥ 0`
and `0` for `x < 0`, and mean `v`.
