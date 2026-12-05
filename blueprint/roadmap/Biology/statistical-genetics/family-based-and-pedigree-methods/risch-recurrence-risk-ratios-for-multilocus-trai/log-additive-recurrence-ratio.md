# Familial relative risk of one locus under the log-additive model

The recurrence-risk
ratio `λ = recurrenceRatio π J f` of a biallelic locus whose counted allele has frequency `p`, with
the Hardy–Weinberg genotype law `π = hweProb p`, the genotype law `J = ibdPairLaw k₀ k₁ k₂ p` of
two relatives sharing `0`, `1` or `2` alleles identical by descent with probabilities `k₀`, `k₁`,
`k₂`, and risk `f(g) = e^(β · g)` for `g` counted alleles. When `1 - p + p · e^β ≠ 0`, as when
`0 ≤ p ≤ 1`, a risk `c · e^(β · g)` with `c ≠ 0` has the same ratio
(`recurrenceRatio_hweProb_ibdPairLaw_exp`), so a penetrance `c · e^(β · g)` with `c > 0` and
values at most `1` has it too, and the ratio is `k₀ + k₁ · r + k₂ · r²` with
`r = (1 - p + p · (e^β)²) / (1 - p + p · e^β)²` (`logAdditiveRecurrenceRatio_eq`).
