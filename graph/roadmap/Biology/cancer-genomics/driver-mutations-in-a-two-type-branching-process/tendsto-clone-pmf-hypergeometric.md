# Hypergeometric limit law for exponential-type growth

Let `n` be a general growth
function with growth exponent `δ = lim_{t → ∞} log n_t / t > 0`, let the death rate satisfy
`0 ≤ β < 1`, and write `γ = δ / (1 - β)`. Then, as `t → ∞`,
`P(Y_t = 0) → 1 - (1 - β) ₂F₁(1, γ; 1 + γ; β)` and, for every `k ≥ 1`,
`P(Y_t = k) → δ Γ(k) / (γ + 1)_k · ₂F₁(k, γ; 1 + γ + k; β)`, where `(x)_k` is the rising
factorial and `P(Y_t = k) = clonePmf n β t k`.

## Sources

- M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2, Corollary 1.
