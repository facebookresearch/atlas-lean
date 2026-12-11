# Partial recursion for pattern counts

Let `M` be a deterministic automaton over a finite
alphabet, with finitely many states, recognizing `A* W` and non `m`-ambiguous, `μ` a starting
function, `π` transition weights and `λ > 0` (the argument `lam`), and suppose that
`‖P̃ⁿ w - Π w‖ ≤ K νⁿ ‖w‖`, with `Π` the argument `Pl`, for every `n : ℕ` and every vector `w`, with
`P̃ = λ⁻¹ P` and `0 ≤ ν < 1`. Then for every `k : ℕ` there are `c ≥ 0` and `α₀` such that
`|P(N_ℓ = k) - P_{k,ℓ-m}(α)| ≤ λ^{ℓ - m} C(ℓ - m - α, k) c ν^{α/(k+1)}` for all `α ≥ α₀` and
`ℓ ≥ m + α`, where `P_{k,ℓ-m}(α) = partialRecursionApprox u P Q 𝟏 λ (ℓ - m) k α`.

Corrected from the source's printed coefficients: `P_{k,ℓ-m}(α)` uses the derived Newton
coefficients `C(ℓ - m - α, r)`, correcting the misprinted `C(ℓ - m - α - k + j', k)` of
Corollary 11.

## Sources

- G. Nuel and J.-G. Dumas, arXiv:1006.3246v4 (2012), Section 3, Corollary 11.
