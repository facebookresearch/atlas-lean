# Stochastic exponents under non-increasing growth rates

Let `V` be a finite type of
traits with decidable equality, and let the landscape `L` and the mutation probabilities `p`
satisfy `L.IsPowerLawModel p`: no edge from a trait to itself, every trait is the end of a walk
from `wt`, edge labels are positive, `α ≥ 0`, `β ≥ 0`, `λ(wt) > 0`, `p n v u ≥ 0` on edges,
`∑_{u : adj v u} p n v u ≤ 1`, `μ(v, u) > 0` on edges and `n^{ℓ(v, u)} p n v u → μ(v, u)` for
every edge. Assume `λ(v) ≤ λ(wt)` for every trait `v`, and let `0 < T₁ < T₂`. Then there are a
probability space `(Ω, P)`, processes `Z n` with law `L.processLaw (p n)` for every `n`, a
process `Z₀` with the law of the one-type landscape `L.wildTypeOnly` with mutation
probabilities `0`, and a random variable `W` with `e^{-λ(wt) t} Z₀(t) → W` almost surely and
law `wLaw (λ(wt) / α(wt))`, such that for every `ε > 0` the probability that
`|X^{(n)}_v(t) - 1_{W > 0} λ(wt) (t - t(v))_+| ≥ ε` for some trait `v` and some
`t ∈ [T₁, T₂]` tends to `0`.

## Sources

- V. Brouard, "Genetic composition of supercritical branching populations under power law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Theorem 2.9 and Corollary 2.12, with `W` from Definition 4.2 and equation (4.6).
