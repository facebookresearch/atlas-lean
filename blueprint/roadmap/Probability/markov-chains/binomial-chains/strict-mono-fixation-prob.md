# The fixation probability increases strictly with the initial state

If `ξ` makes the
binomial chain on `{0, …, N}` absorbing (`MathlibExt.Probability.BinomialChain.IsAbsorbing`) and
is strictly increasing, then `fixationProb N ξ` is strictly increasing on `{0, …, N}`.

## Sources

- T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, J. Math. Biol. 76 (2018), 1–35, Proposition 2(ii); derived here from the first-step equations `p i = E[p(X') | X = i]` at every state and the strict increase of binomial expectations of a nondecreasing nonconstant function (`ProbabilityTheory.strictMonoOn_sum_binomial_mul`).
