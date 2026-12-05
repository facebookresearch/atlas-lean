# Lagrange multipliers

**Lagrange multipliers** on a manifold. Let `x₀` be an interior point of a real manifold `M`
modelled on a complete real normed space `E` (possibly with boundary or corners), and let
`f : M → ℝ` and a finite family `φ : ι → M → ℝ` be `C¹` at `x₀`. If `f` has a local extremum at
`x₀` on the set `{x | ∀ i, φ i x = φ i x₀}`, then there are real numbers `Λ i` and `Λ₀`, not all
zero, with `∑ i, Λ i • mfderiv I 𝓘(ℝ) (φ i) x₀ + Λ₀ • mfderiv I 𝓘(ℝ) f x₀ = 0`.
