# Mixed moment growth implies mixed sub-exponential tails

If the `Lᵖ` norm of a real
random variable is at most `a * p + b * Real.sqrt p` for every real `p ≥ p₀`, where
`a, b ≥ 0` and `p₀ ≥ 1`, then its strict upper tail at
`exp(1) * (a * pδ + b * sqrt(pδ))`, with `pδ = max p₀ (log(exp(1) / δ))`, has probability
at most `δ`; the complementary event has probability at least `1 - δ`.

Taking `p₀ = 2` gives the mixed moment bound starting at exponent two. Taking `p₀ = 1`
gives the refinement with `pδ = log(exp(1) / δ)`, since this logarithm is at least one
for `0 < δ < 1`. We explicitly assume that the random variable is almost everywhere
strongly measurable.

## Sources

- O. Bousquet, Y. Klochkov and N. Zhivotovskiy, *Sharper Bounds for Uniformly Stable Algorithms*, COLT (2020), Lemma 1, https://arxiv.org/abs/1910.07833.
