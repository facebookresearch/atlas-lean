# Stochastic exponents on the mono-directional path

Let `ℓ, α, β, μ : ℕ → ℝ` be the
labels of the edges `(i, i + 1)`, the division rates, the death rates and the limiting
coefficients of the traits of the path `0 → 1 → 2 → ⋯`, and `p n i ∈ [0, 1]` the probability
that a daughter of a trait-`i` cell mutates to `i + 1`. Assume some `c > 0` has `c ≤ ℓ i` for
every `i` (`inf_i ℓ(i, i + 1) > 0`), `α i ≥ 0`, `β i ≥ 0`, `λ(0) = α 0 - β 0 > 0`, `μ i > 0`
and `n^{ℓ i} p n i → μ i` for every `i`. Let `N` be a natural number and `0 < T₁ < T₂`. Then for
the truncated path landscape on `Fin (N + 2)` there are a probability space `(Ω, P)`,
processes `Z n` with law `processLaw` of that landscape and mutation probabilities `p n` for
every `n`, a process `Z₀` with the law of its one-type landscape `wildTypeOnly` with mutation
probabilities `0`, and a random variable `W` with `e^{-λ(0) t} Z₀(t) → W` almost surely and
law `wLaw (λ(0) / α(0))`, such that for every `ε > 0` the probability that
`|X^{(n)}_i(t) - 1_{W > 0} λ_max(i) (t - t̃(i))_+| ≥ ε` for some trait `i ≤ N` and some
`t ∈ [T₁, T₂]` tends to `0`, where `λ_max(i) = max_{j ≤ i} λ(j)` and
`t̃(i) = ∑_{j < i} ℓ(j) λ(0) / λ_max(j)`.

## Sources

- V. Brouard, "Genetic composition of supercritical branching populations under power law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Theorem 2.9 and Corollary 2.10, with `W` from Definition 4.2 and equation (4.6).
