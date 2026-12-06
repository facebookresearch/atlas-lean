# Moments of lifetime reproductive output

For a finite absorbing Markov reward process,
almost every trajectory is absorbed, every power of the lifetime output is integrable, the
fundamental matrix `N = (1 − U)⁻¹` inverts `1 − U`, the first moment is
`ρ₁ = Nᵀ Z (P ∘ R₁)ᵀ 1`, and the raw moments satisfy the binomial recurrence
`ρ_m = Nᵀ [Z (P ∘ R_m)ᵀ 1 + ∑_{k=1}^{m-1} (m choose k) (U ∘ R̃_{m-k})ᵀ ρ_k]`, where `R_k` holds the
`k`-th reward moments and `R̃_k` their living block. Rewards on fatal transitions count.
Here the process has at least one living and at least one dead state (`0 < τ`, `0 < α`), the
column-stochastic transition matrix `P = [U 0; M 1]` has `ρ(U) < 1`, and every reward law out of
a living state has finite moments of every positive order.

## Sources

- H. Caswell, "Beyond R0: demographic models for variability of lifetime reproductive output", PLoS ONE 6(6) (2011), e20809, Analysis and Proposition 1, Eqs. (10)–(13), https://doi.org/10.1371/journal.pone.0020809; S. F. van Daalen and H. Caswell, "Lifetime reproductive output: individual stochasticity, variance, and sensitivity analysis", Theoretical Ecology 10 (2017), 355–374, Theorem 1, Eqs. (2)–(4), (10)–(24), https://doi.org/10.1007/s12080-017-0335-2.
