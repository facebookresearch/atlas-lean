# Relative error of the partial recursion

In the setting of
`exists_abs_countProb_sub_partialRecursionApprox_le`, for every `k : ℕ` there are `c ≥ 0` and `α₀`
such that, for all `α ≥ α₀` and `ℓ ≥ m + α` with `P(N_ℓ = k) > 0`, the relative error
`|(P_{k,ℓ-m}(α) - P(N_ℓ = k)) / P(N_ℓ = k)|` is at most
`λ^{ℓ - m} / P(N_ℓ = k) · C(ℓ - m - α, k) · c ν^{α/(k+1)}`.

Corrected from the source's printed coefficients: `P_{k,ℓ-m}(α)` uses the derived Newton
coefficients `C(ℓ - m - α, r)`, correcting the misprinted `C(ℓ - m - α - k + j', k)` of
Corollary 11.

## Sources

- G. Nuel and J.-G. Dumas, arXiv:1006.3246v4 (2012), Section 3, Corollary 11.
