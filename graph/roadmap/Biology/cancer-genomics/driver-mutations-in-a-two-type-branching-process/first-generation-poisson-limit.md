# Poisson point-process limit of the first generation (Theorem 3)

Under the hypotheses
of `firstGeneration_laplace_limit` (`V₀ > 0`, `0 ≤ d₀ < a₀`, `u₁ > 0`, `b > 0`, `g` measurable
with `0 ≤ g ≤ G` on `[0, b]`, continuous at `b` from the left, `g(b) > 0`), write
`λ₀ = a₀ - d₀`, `α = λ₀ / (λ₀ + b)`, `S(t) = firstScale a₀ d₀ b t`,
`A = poissonConst (g b) a₀ λ₀ b · u₁ · V₀` and `η_t = firstClusterIntensity V₀ a₀ d₀ u₁ b g t`
for the intensity of the first-generation clone sizes. Then:

* for every `z > 0`, the expected number `η_t {n | z < S(t) n}` of clones contributing more
  than `z` to `S(t) Z₁(t)` tends to `A z^{-α}`;
* every probability law `V₁` on `ℝ` to which `S(t) Z₁(t)` converges in distribution (tested
  against bounded continuous functions) has, for every `θ ≥ 0`, the Laplace transform
  `∫ e^{-θ v} dV₁(v) = exp(-∫ (1 - e^{-θ z}) dμ(z))` of the sum of the points of a Poisson
  process with mean measure `μ = poissonMeanMeasure A α`, for which `μ(z, ∞) = A z^{-α}`.

## Sources

- R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010); arXiv:1003.1927, Section 1.1, Theorem 3; proof and the constant `A_1(λ₀, b)` in Section 3.
