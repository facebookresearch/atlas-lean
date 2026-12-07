# Mixed moment growth implies mixed sub-exponential tails

If the `Lᵖ` norm of a real
random variable is at most `a * p + b * Real.sqrt p` for every real `p ≥ p₀`, where
`a, b ≥ 0` and `p₀ ≥ 1`, then for every `0 < δ < 1` the strict upper tail of the absolute value of `Y` at
`exp(1) * (a * pδ + b * sqrt(pδ))`, with `pδ = max p₀ (log(exp(1) / δ))`, has probability
at most `δ`; the complementary event has probability at least `1 - δ`.

The random variable is assumed almost everywhere strongly measurable.

## Sources

- O. Bousquet, Y. Klochkov and N. Zhivotovskiy, *Sharper Bounds for Uniformly Stable Algorithms*, COLT (2020), §2.2, Lemma 1 (moment-to-tail direction), https://arxiv.org/abs/1910.07833. The lemma states the case `p₀ = 1`, where `pδ = log(exp(1) / δ)`. The arbitrary-cutoff form adapts the Markov argument in Appendix A.
