# Mean of a product of independent random multipliers

Let `μ` be a probability measure
on `Ω` and let `M : ℕ → Ω → ℝ` be measurable random variables that are mutually independent
under `μ` and share the mean `m`, that is, `∫ ω, M j ω ∂μ = m` for every `j`. Then, for every
`k`, `∫ ω, ∏ j ∈ range k, M j ω ∂μ = m ^ k`. This is
`ProbabilityTheory.iIndepFun.integral_fun_prod_eq_prod_integral` for `M 0, …, M (k - 1)`.

## Sources

- C.-H. Hsieh, "On control of epidemics with application to COVID-19", arXiv:2011.00790 (2020), proof of Lemma 5.1. https://doi.org/10.48550/arXiv.2011.00790
