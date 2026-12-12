# Case Control Law

Genotype law conditioned on disease status: `weightedLaw` of the carrier-status weights
`genotypeWeight q c * penetrance γ f₀ c` for a case (`affected = true`) and
`genotypeWeight q c * (1 - penetrance γ f₀ c)` for an unaffected control (`affected = false`).
Homozygous carriers are omitted.
