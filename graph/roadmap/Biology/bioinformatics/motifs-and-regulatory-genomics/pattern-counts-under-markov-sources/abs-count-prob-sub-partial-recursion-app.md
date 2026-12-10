# Error of the partial recursion for pattern counts

Let `M` be a deterministic automaton over
a finite alphabet, with finitely many states, recognizing `A* W` and non `m`-ambiguous, `μ` a
starting function, `π` transition weights, `λ > 0` (the argument `lam`) and `m + α ≤ ℓ`, and let
`D^j_k` be the differences of the coefficient vectors of `(P̃ + y Q̃)ⁱ 𝟏`, with `P̃ = λ⁻¹ P` and
`Q̃ = λ⁻¹ Q`. If `‖D^k_k(i) - D^k_k(α + k)‖ ≤ ε` for every `i ≥ α + k`, then
`|P(N_ℓ = k) - P_{k,ℓ-m}(α)| ≤ λ^{ℓ - m} (∑_q |u_q|) C(ℓ - m - α, k) ε`, where
`P_{k,ℓ-m}(α) = λ^{ℓ - m} ∑_{r ≤ k} C(ℓ - m - α, r) (u ⬝ D^r_k(α + r))` is
`partialRecursionApprox u P Q 𝟏 λ (ℓ - m) k α`.

Corrected from the source's printed coefficients: `P_{k,ℓ-m}(α)` uses the derived Newton
coefficients `C(ℓ - m - α, r)`, correcting the misprinted `C(ℓ - m - α - k + j', k)` of
Corollary 11 and `C(i - α - k + j' - j, k - j)` of Proposition 10.

## Sources

- G. Nuel and J.-G. Dumas, arXiv:1006.3246v4 (2012), Section 3, Proposition 10 and Corollary 11.
