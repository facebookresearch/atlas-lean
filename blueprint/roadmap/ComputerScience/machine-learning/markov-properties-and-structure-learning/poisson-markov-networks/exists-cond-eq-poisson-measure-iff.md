# Existence of a joint law with Poisson node conditionals

Let `V` be a finite linearly
ordered set, `θ : V → ℝ` and `Θ` a symmetric real `V × V` matrix. Some probability mass function
`P` on `ℕ^V` has, for every node `s` and configuration `x` whose event
`{y | y t = x t for all t ≠ s}` has positive probability, the Poisson law with mean
`exp(θ_s + ∑_{t ≠ s} Θ_st x_t)` (`condMean θ Θ s x`) as the law of `X_s` conditioned on that
event, iff `Θ s t ≤ 0` for all `s ≠ t`.

## Sources

- E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2: the Poisson graphical model requires `θ_st ≤ 0`.
