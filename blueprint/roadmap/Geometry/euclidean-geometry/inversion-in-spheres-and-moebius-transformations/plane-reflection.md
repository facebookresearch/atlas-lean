# Plane Reflection

Reflection of `E` in the hyperplane `{x | ⟪a, x⟫ = t}`, `x ↦ x + 2 (t - ⟪a, x⟫) a`. It is
defined for every `a` but is the reflection only for a unit normal `‖a‖ = 1`; then it agrees with
Mathlib's `EuclideanGeometry.reflection` in the affine hyperplane
`AffineSubspace.mk' (t • a) (ℝ ∙ a)ᗮ` (`planeReflection_eq_reflection`).
