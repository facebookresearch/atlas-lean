# Uniqueness of the Poisson Markov network given its node conditionals

Let `V` be a
finite linearly ordered set, `θ : V → ℝ` and `Θ` a symmetric real `V × V` matrix. Let `P` be a
probability mass function on `ℕ^V` such that, for every node `s` and configuration `x` whose
event `{y | y t = x t for all t ≠ s}` has positive probability, the law of `X_s` under `P`
conditioned on that event is the Poisson law with mean `exp(θ_s + ∑_{t ≠ s} Θ_st x_t)`
(`condMean θ Θ s x`). Then the weight of
the Poisson Markov network is summable and `P` is its joint law (`joint`).

## Sources

- E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2, Proposition 1 (the node conditionals specify a unique joint law).
