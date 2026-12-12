# Long-genome limit of the deterministic Moran trajectories of the quasispecies model

Let `κ ≥ 2`, `a ≥ 0`, and let `f : ℕ → ℝ` be positive fitnesses with `f(k) → 1`. Let
`ℓₙ → ∞` and `qₙ ∈ (0, 1)` with `qₙ → 0` and `ℓₙ qₙ → a`. For every `n` let `xₙ : ℕ → ℝ^{ℓₙ+1}`
satisfy `xₙ,ₖ(m + 1) = ∑ᵢ xₙ,ᵢ(m) f(i) M(i, k) / ∑ᵢ xₙ,ᵢ(m) f(i)` for all `m` and `k`, where `M`
is the class mutation matrix with parameters `κ`, `ℓₙ`, `qₙ`, with `xₙ(0)` having nonnegative
entries summing to one; write `xₙ,ₖ(m) = 0` for `k > ℓₙ`. Let `y : ℕ → ℕ → ℝ` satisfy
`yₖ(m + 1) = ∑_{i=0}^{k} yᵢ(m) f(i) e^{-a} a^{k-i} / (k-i)! / ∑_{i ≥ 0} yᵢ(m) f(i)` for all `m`
and `k`, with `y(0)` having nonnegative entries summing to one. If `xₙ,ₖ(0) → yₖ(0)` for every
`k`, then `xₙ,ₖ(m) → yₖ(m)` for every `m` and `k`.

Dalmau (2017) states this, by analogy with Theorem 3.2, for `a > 0` and fitnesses satisfying
Assumption (B), `f(0) > f(k) > 0` for `k ≥ 1` and `f(k) → 1`.

## Sources

- J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1 (2017), Section 2 (the models (DM) and (DM∞)) and the sentence after Theorem 3.3.
