# Divergence of the Poisson Markov network weight along a diagonal

Let `V` be a finite
linearly ordered set, `θ : V → ℝ`, `Θ` a real `V × V` matrix and `a < b` nodes with
`Θ a b > 0`. For `n : ℕ` let `x⁽ⁿ⁾` be the configuration with `x⁽ⁿ⁾_a = x⁽ⁿ⁾_b = n` and all other
counts `0`, at which the weight of the Poisson Markov network is
`exp((θ_a + θ_b) n + Θ_ab n²) / (n!)²` (`weight_update_update_zero`). Then
`w(x⁽ⁿ⁾) → ∞` as `n → ∞`.

## Sources

- E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2: the log-partition function is finite only if `θ_st ≤ 0`.
