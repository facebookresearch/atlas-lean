# First-order sizes of the mutant subpopulations

Let `V` be a finite type of traits
with decidable equality, and let the landscape `L` and the mutation probabilities `p` satisfy
`L.IsPowerLawModel p`: no edge from a trait to itself, every trait is the end of a walk from
`wt`, edge labels are positive, `α ≥ 0`, `β ≥ 0`, `λ(wt) > 0`, `p n v u ≥ 0` on edges,
`∑_{u : adj v u} p n v u ≤ 1`, `μ(v, u) > 0` on edges and `n^{ℓ(v, u)} p n v u → μ(v, u)` for
every edge. Assume `λ(v) ≤ λ(wt)` for every trait `v`. Then there are a probability space
`(Ω, P)`, processes `Z n` with law `L.processLaw (p n)` for every `n`, a process `Z₀` with the
law of the one-type landscape `L.wildTypeOnly` with mutation probabilities `0`, and a random
variable `W` with `e^{-λ(wt) t} Z₀(t) → W` almost surely and law `wLaw (λ(wt) / α(wt))`, such
that for every trait `v ≠ wt`, every compact set `K ⊆ (t(v), ∞) × ℝ` and every `ε > 0`, the
probability that some `(t, s) ∈ K` has the distance between
`Z^{(n)}_v(𝔱^{(n)}_t + s) / (n^{t - t(v)} log^{θ(v)} n e^{λ(wt) s})` and
`W ∑_{γ ∈ A(v)} w_γ(t)` at least `ε` tends to `0`, and so do
the corresponding probabilities with `𝔱^{(n)}_t` replaced by the
hitting time `η^{(n)}_t` of `n^t` by the wild type, or by the hitting time `σ^{(n)}_t` of `n^t`
by the total population, and `W` replaced by `1_{W > 0}`; a hitting time of a level that is
never reached is `0`.

## Sources

- V. Brouard, "Genetic composition of supercritical branching populations under power law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Theorem 2.7, with `W` from Definition 4.2 and equation (4.6).
