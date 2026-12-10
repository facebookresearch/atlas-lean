# Long-genome limit of the trajectories of Eigen's quasispecies model

Let `κ ≥ 2`,
`a ≥ 0`, and let `f : ℕ → ℝ` be positive fitnesses with `f(k) → 1`. Let `ℓₙ → ∞` and
`qₙ ∈ (0, 1)` with `qₙ → 0` and `ℓₙ qₙ → a`. For every `n` let `xₙ` solve Eigen's system for the
classes `{0, …, ℓₙ}`, the fitnesses `f(0), …, f(ℓₙ)` and the class mutation matrix with
parameters `κ`, `ℓₙ`, `qₙ`, on `t ≥ 0`, with `xₙ(0)` having nonnegative entries summing to one;
write `xₙ,ₖ = 0` for `k > ℓₙ`. Let `y` solve the infinite class system with `y(0)` having
nonnegative entries summing to one. If `xₙ,ₖ(0) → yₖ(0)` for every `k`, then for every `k` and
every `T`, `xₙ,ₖ(t) → yₖ(t)` uniformly for `t ∈ [0, T]`.

Dalmau (2017), Theorem 3.2, states this for `a > 0`, `T > 0` and fitnesses satisfying
Assumption (B), `f(0) > f(k) > 0` for `k ≥ 1` and `f(k) → 1`.

## Sources

- J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1 (2017), Theorem 3.2 and its proof in Section 5, corrected: there `δ` is chosen after constants that grow with the number `n ≥ N(δ)` of classes compared; here the mean-fitness term is bounded once using `∑ₖ yₖ(t) ≤ 1`, so that the Grönwall rate `3B + 1`, with `|f| ≤ B`, does not depend on the number of classes compared.
