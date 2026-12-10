# Stable Laplace limit of the first generation (Theorem 2)

Let `V₀ > 0`, `0 ≤ d₀ < a₀`,
`u₁ > 0` and `b > 0`, and let `g` be measurable with `0 ≤ g ≤ G` on `[0, b]`, continuous at `b`
from the left (`ContinuousWithinAt g (Iic b) b`) and with `g(b) > 0`. Write `λ₀ = a₀ - d₀`,
`α = λ₀ / (λ₀ + b)`, `S(t) = firstScale a₀ d₀ b t = t^{1 + b/λ₀} e^{-(λ₀ + b) t}` and
`c_1 = firstConst (g b) a₀ λ₀ b`, and let `μ_t = firstGenerationLaw V₀ a₀ d₀ u₁ b g t` be the
law of `Z₁(t)`. Then:

* for every `θ ≥ 0`, `∫ e^{-θ S(t) n} dμ_t(n) → exp(-V₀ u₁ θ^α c_1)` as `t → ∞`;
* there is a probability law `V₁` on `[0, ∞)` with `∫ e^{-θ v} dV₁(v) = exp(-V₀ u₁ θ^α c_1)`
  for every `θ ≥ 0`, such that `∫ φ(S(t) n) dμ_t(n) → ∫ φ dV₁` for every bounded continuous
  `φ : ℝ → ℝ` (convergence in distribution of `S(t) Z₁(t)` to `V₁`);
* `V₁` is stable of index `α` (`IsStable`), and there are `C₁, C₂ > 0` with
  `C₁ v^{-α} ≤ P(V₁ > v) ≤ C₂ v^{-α}` for all large `v`.

## Sources

- R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010); arXiv:1003.1927, Section 1.1, Theorem 2 and Eq. (1.1), with the constant of Eq. (3.8) and the tail remark after Theorem 2; proof in Section 3.
