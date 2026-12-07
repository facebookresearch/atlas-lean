# Long-genome limit of the class mutation matrix

Let `κ ≥ 2` and `a ≥ 0`, and let
`ℓₙ → ∞` and `qₙ ∈ [0, 1]` with `qₙ → 0` and `ℓₙ qₙ → a`. Let `Mₙ` be the class mutation matrix
with parameters `κ`, `ℓₙ`, `qₙ`, with `Mₙ(i, k)` read as `0` when `i > ℓₙ` or `k > ℓₙ`. Then:
* forward mutations become Poisson(`a`): `Mₙ(i, k) → e^{-a} a^{k-i} / (k-i)!` for all `i ≤ k`;
* back mutations vanish, uniformly in the parent class: for every `k` and every `ε > 0`,
  eventually `Mₙ(i, k) ≤ ε` for every `i` with `k < i ≤ ℓₙ`.

Dalmau (2017), Section 2, states that in this regime, with `a > 0` and `q ∈ (0, 1)`, `M`
converges to `M∞(i, k) = e^{-a} a^{k-i} / (k-i)!` for `k ≥ i` and `M∞(i, k) = 0` for `k < i`.

## Sources

- J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1 (2017), Section 2 (the infinite mutation matrix `M∞`); the proof uses `ProbabilityTheory.tendsto_binomial_real_singleton_poisson`.
