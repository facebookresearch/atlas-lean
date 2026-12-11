# Causal Differentiation

Causal-variant differentiation `F_STC = ∑ₛ (βₛ² / h²) (p_{s,1} − p_{s,0})² / Var(gₛ)`, with
`h² = ∑ₛ βₛ²` (`snpHeritability`): the squared ancestral allele-frequency difference over the
genotype variance, averaged over SNPs with weights `βₛ²/h²`. Division is total: when all effects
vanish this expression is zero and the ratio interpretation is unused.
