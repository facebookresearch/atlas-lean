# Case Control Law

`weightedLaw` of the carrier-status weights `genotypeWeight q c * penetrance γ f₀ c` for a
case (`affected = true`) and `genotypeWeight q c * (1 - penetrance γ f₀ c)` for an unaffected
control (`affected = false`); homozygous carriers are omitted. Under the bounds `q < 1`,
`0 < f₀ < 1` and `γ * f₀ < 1`, both weights are nonnegative and the total weight is positive for
either status, so this is the carrier-status law conditional on that disease status. When the
total weight is zero, for example at `q = 1`, it is the zero measure.
