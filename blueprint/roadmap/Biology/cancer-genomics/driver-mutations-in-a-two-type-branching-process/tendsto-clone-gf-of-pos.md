# Limit of the generating function for exponential-type growth

For a general growth
function `n` with growth exponent `δ = lim_{t → ∞} log n_t / t > 0`, death rate `β < 1` and
`|s| < 1`, `E[s^{Y_t}] - β → δ · limitGF β δ s` as `t → ∞`; if moreover `|ξ| < 1`,
`ξ = (β - s) / (1 - s)`, the limit is `(1 - β) (1 - ₂F₁(1, γ; 1 + γ; ξ))` with
`γ = δ / (1 - β)`.

## Sources

- M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2, Corollary 1 (case `γ* > 0`).
