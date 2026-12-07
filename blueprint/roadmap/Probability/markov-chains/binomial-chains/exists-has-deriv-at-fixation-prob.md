# The fixation probability depends differentiably on the success probabilities

Let
`t ↦ ξ t` be a family of success probabilities of binomial chains on `{0, …, N}` that are
absorbing (`MathlibExt.Probability.BinomialChain.IsAbsorbing`) for every `t` near `t₀`, with
`t ↦ ξ t i` differentiable at `t₀` for every state `i`. Then for every state `i`,
`t ↦ fixationProb N (ξ t) i` is differentiable at `t₀`.

## Sources

- T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, J. Math. Biol. 76 (2018), 1–35, proof of Proposition 2(i) (Section 5.3), by the implicit function theorem; derived here from the differentiability of absorption probabilities (`Matrix.hasDerivAt_limUnder_pow_apply`).
