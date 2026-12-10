# The fixation probability increases with the initial state

If `ξ` makes the binomial
chain on `{0, …, N}` absorbing (`MathlibExt.Probability.BinomialChain.IsAbsorbing`) and is
monotone, then `fixationProb N ξ` is monotone.

## Sources

- derived here, as the limit of the `n`-step weights `Pⁿ(i, N)`, which are monotone in `i` by induction on `n` and the stochastic monotonicity of the binomial laws (`ProbabilityTheory.monotoneOn_sum_binomial_mul`).
