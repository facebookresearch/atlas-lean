# Error threshold for the equilibria of Eigen's model in the long-genome limit

Let `κ ≥ 2`,
`a > 0`, and let `f : ℕ → ℝ` be positive fitnesses with `f(k) < f(0)` for every `k ≥ 1` and
`f(k) → 1`. Let `ℓₙ → ∞` and `qₙ ∈ (0, 1)` with `qₙ → 0` and `ℓₙ qₙ → a`, and for every `n` let
`x*ₙ` have nonnegative entries summing to one and be a zero of Eigen's vector field for the classes
`{0, …, ℓₙ}`, the fitnesses `f(0), …, f(ℓₙ)` and the class mutation matrix with parameters `κ`,
`ℓₙ`, `qₙ`; write `x*ₙ,ₖ = 0` for `k > ℓₙ`. Then for every `k`:
* if `f(0) e^{-a} < 1`, then `x*ₙ,ₖ → 0`;
* if `f(0) e^{-a} > 1`, then `x*ₙ,ₖ → ρₖ`, where `ρ` is a stationary probability vector of the
  infinite class system with `ρ₀ > 0`.

Dalmau (2017), Theorem 3.3, states the first case for `f(0) e^{-a} ≤ 1`.

## Sources

- J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1 (2017), Theorem 3.3 and its proof in Section 6.
