# The fixation weight of an absorbing binomial chain is its absorption probability

If `ξ`
satisfies `MathlibExt.Probability.BinomialChain.IsAbsorbing`, then `P = matrix N ξ` is stochastic
and `N` absorbs, and the `n`-step transition weights `Pⁿ(i, N)` converge to
`fixationProb N ξ i`: it is the probability that the chain started at `i` is absorbed at `N`.

## Sources

- D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017), Section 9.2; derived here from `Matrix.tendsto_pow_apply_of_absorbing`.
