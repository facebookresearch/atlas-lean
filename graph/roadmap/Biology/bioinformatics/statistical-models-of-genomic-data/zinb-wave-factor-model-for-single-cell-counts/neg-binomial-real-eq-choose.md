# Negative binomial mass in binomial-coefficient form

For every real size `φ`, real mean `μ`
and count `x`, the negative binomial mass `negBinomialReal φ μ x` is

`f_NB(x; μ, φ) = C(φ + x - 1, x) · (μ / (μ + φ)) ^ x · (φ / (μ + φ)) ^ φ`,

where `C(r, x) = Ring.choose r x = r (r - 1) ⋯ (r - x + 1) / x!` is the generalized binomial
coefficient and `(φ / (μ + φ)) ^ φ` is a real power. On the parameter domain `φ > 0`, `μ ≥ 0` it is
the mass of the negative binomial law with mean `μ` and variance `μ + μ² / φ`
(`ProbabilityTheory.hasSum_negBinomialReal`, `ProbabilityTheory.hasSum_mul_negBinomialReal`,
`ProbabilityTheory.variance_negBinomial`).

## Sources

- Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq model”, the mass function `f_NB` after Eq. (1), https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047.
