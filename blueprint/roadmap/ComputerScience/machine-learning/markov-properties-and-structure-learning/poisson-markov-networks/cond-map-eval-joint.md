# Node conditionals of the Poisson Markov network

Let `V` be a finite linearly ordered
set, `θ : V → ℝ`, `Θ` a symmetric real `V × V` matrix whose weight `w` is summable, and `P` the
joint law `x ↦ w(x) / ∑_y w(y)` (`joint`). For every node `s` and configuration `x : V → ℕ`,
the law of `X_s` under `P` conditioned on `X_t = x_t` for all `t ≠ s` is the Poisson law with mean
`condMean θ Θ s x = exp(θ_s + ∑_{t ≠ s} Θ_st x_t)`.

## Sources

- E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2, Eqs. (8) and (9) with `B(X) = X` and `C(X) = -log X!`.
