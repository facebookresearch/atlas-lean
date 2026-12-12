/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import MathlibExt.Analysis.InnerProductSpace.EuclideanCross
public import MathlibExt.Analysis.InnerProductSpace.InvNormHarmonic

/-! # Vector potential and field of a magnetic dipole -/

namespace WantedExt.Physics

open Real

/-- Let `μ₀ > 0` and let `m` be any magnetic moment in Euclidean `ℝ³`. Put
`r̂ = ‖r‖⁻¹ • r`, `A r = (μ₀ / (4 * π * ‖r‖ ^ 3)) • (m × r)`,
`B r = (μ₀ / (4 * π * ‖r‖ ^ 3)) • ((3 * ⟪m, r̂⟫) • r̂ - m)`, and
`ψ r = ⟪m, r⟫ / (4 * π * ‖r‖ ^ 3)`. At every `r ≠ 0`, the curl of `A` equals `B`,
`div A = 0`, `div B = 0`, `curl B = 0`, and `B = -μ₀ • gradient ψ`.
Thus the magnetic field has the electric-dipole angular pattern.

Curl and divergence use the positively oriented standard orthonormal basis:
`curl F = ∑ᵢ eᵢ × ∂ᵢ F` and `div F = ∑ᵢ ⟪eᵢ, ∂ᵢ F⟫`.
The harmonicity of `‖r‖⁻¹` away from zero is supplied by
`MathlibExt.Analysis.laplacian_inv_norm_eq_zero`.
In the source's units, `μ₀ = 1 / (ε₀ * c ^ 2)`; for a small plane current loop,
`m = (I * area) • n`, where `n` is the unit normal given by the right-hand rule.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume II, New Millennium Edition, Basic Books, 2010, Section 14-5, Eqs. (14.28)–(14.36),
https://www.feynmanlectures.caltech.edu/II_14.html. -/
public theorem_wanted magneticDipole_vectorPotential_and_field {μ₀ : ℝ} (hμ : 0 < μ₀)
    (m : EuclideanSpace ℝ (Fin 3)) :
    let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i 1
    let curl : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
        EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun F r =>
      ∑ i : Fin 3, EuclideanSpace.cross (e i) (fderiv ℝ F r (e i))
    let div : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
        EuclideanSpace ℝ (Fin 3) → ℝ := fun F r =>
      ∑ i : Fin 3, inner ℝ (e i) (fderiv ℝ F r (e i))
    let rhat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun r => ‖r‖⁻¹ • r
    let A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun r =>
      (μ₀ / (4 * π * ‖r‖ ^ 3)) • EuclideanSpace.cross m r
    let B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun r =>
      (μ₀ / (4 * π * ‖r‖ ^ 3)) • ((3 * inner ℝ m (rhat r)) • rhat r - m)
    let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun r => inner ℝ m r / (4 * π * ‖r‖ ^ 3)
    ∀ r : EuclideanSpace ℝ (Fin 3), r ≠ 0 →
      curl A r = B r ∧
      div A r = 0 ∧
      div B r = 0 ∧
      curl B r = 0 ∧
      B r = (-μ₀) • gradient ψ r

end WantedExt.Physics
