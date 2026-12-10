# Normalizability of the Poisson Markov network

Let `V` be a finite linearly ordered set,
`θ : V → ℝ` and `Θ` a real `V × V` matrix. The weight
`w(x) = exp(∑_s θ_s x_s + ∑_{s<t} Θ_st x_s x_t − ∑_s log x_s!)` of the Poisson Markov network
is summable over `x : V → ℕ` iff `Θ s t ≤ 0` for all `s < t`.

If all these entries are nonpositive, `w(x)` is at most `∏_s e^{θ_s x_s} / x_s!`, a product of
Poisson series; if `Θ a b > 0` for some `a < b`, `w` tends to infinity along the configurations
that are `n` at `a` and `b` and `0` elsewhere (`tendsto_weight_update_update`).

## Sources

- E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2, where `A(θ) < ∞` is shown to imply `θ_st ≤ 0` for the Poisson graphical model.
