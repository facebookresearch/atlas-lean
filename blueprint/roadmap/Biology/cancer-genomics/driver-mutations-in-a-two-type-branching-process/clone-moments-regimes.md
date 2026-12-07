# Three regimes of the clone size mean and variance

Let `n` be a general growth function
with growth exponent `δ = lim_{t → ∞} log n_t / t`, let the death rate satisfy `0 ≤ β < 1`, and
write `λ = 1 - β`, `m_t = E[Y_t] = ∑_k k P(Y_t = k)` and `v_t = ∑_k k² P(Y_t = k) - m_t²` for the
mean and variance of the clone size law `P(Y_t = k) = clonePmf n β t k`. Call `f`
subexponential when `log f(t) / t → 0` as `t → ∞`. Then, as `t → ∞`:

* if `λ < δ`, `m_t → δ / (δ - λ)`;
* if `δ = λ`, `m_t ∼ s₁(t)` for a subexponential `s₁` with `s₁(t) → ∞`;
* if `δ < λ`, `m_t ∼ e^{(λ - δ) t} s₂(t)` for a subexponential `s₂`;
* if `2 λ < δ`, `v_t → (δ / λ) (2 / (δ - 2 λ) - (2 - λ) / (δ - λ)) - (δ / (δ - λ))²`;
* if `δ = 2 λ`, `v_t ∼ s₃(t)` for a subexponential `s₃` with `s₃(t) → ∞`;
* if `δ < 2 λ`, `v_t ∼ e^{(2 λ - δ) t} s₄(t)` for a subexponential `s₄`.

## Sources

- M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2, Theorem 2 and Definition 1.
