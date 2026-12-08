# Defining data of regular submodels, tangent spaces and pathwise differentiability

For a family `model` of probability laws on `𝓧` and `P₀ ∈ model`, with `L²₀(P₀)` the
mean-zero subspace `meanZeroL2`, the data consist of:
- the fact that `h ∈ L²₀(P₀)` if and only if `∫ h dP₀ = 0`;
- a predicate `regular γ s` on curves `γ : ℝ → model` and `s ∈ L²₀(P₀)`, holding if and only
  if `γ 0 = P₀` and `HasQuadraticMeanDerivative` holds for `γ`, `P₀` and `s`;
- the tangent set: the `s` with `regular γ s` for some `γ`;
- the tangent space: the closure of the linear span of the tangent set in `L²₀(P₀)`;
- a predicate `pathwiseDifferentiable ψ` on `ψ : model → ℝ`, holding if and only if some
  `φ ∈ L²₀(P₀)` satisfies: for every `γ` and `s` with `regular γ s`, `η ↦ ψ (γ η)` has
  derivative `⟨φ, s⟩` at `0`;
- for each `k`, a predicate on `ψ : model → ℝᵏ`, holding if and only if every coordinate of
  `ψ` is pathwise differentiable.
