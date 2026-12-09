# Mean of a scalar recursion with independent random multipliers

Let `μ` be a
probability measure on `Ω`, let `M : ℕ → Ω → ℝ` be measurable random variables that are
mutually independent under `μ` and share the mean `m`, and let `X : ℕ → Ω → ℝ` satisfy
`X 0 ω = c` and `X (k + 1) ω = M k ω * X k ω` for every `ω` and `k`. Then, for every `k`,
`∫ ω, X k ω ∂μ = c * m ^ k`.

## Sources

- C.-H. Hsieh, "On control of epidemics with application to COVID-19", arXiv:2011.00790 (2020), Lemma 5.1. https://doi.org/10.48550/arXiv.2011.00790
