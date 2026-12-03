/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.DandelinSpheres
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set
open scoped RealInnerProductSpace

namespace EuclideanGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A circular section at unit height with the normal pointing toward the apex. The point
`v + w` on the section witnesses the focal sum, with both spheres genuinely meeting the plane. -/
example (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫ = 0) :
    ∃ f₁ f₂ : V, ∃ A : ℝ, dist f₁ f₂ < 2 * A ∧
      IsDandelinFocus (0 : V) v (-v) (Real.pi / 4) (-1) f₁ ∧
      IsDandelinFocus (0 : V) v (-v) (Real.pi / 4) (-1) f₂ ∧
      dist (v + w) f₁ + dist (v + w) f₂ = 2 * A := by
  have hwv : ⟪w, v⟫ = 0 := (real_inner_comm _ _).trans hvw
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hnorm : ‖v + w‖ = Real.sqrt 2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [norm_add_sq_real, hvw, hv, hw, hsq]
    norm_num
  have hplane : v + w ∈ coneSectionPlane (0 : V) (-v) (-1) := by
    simp [coneSectionPlane, inner_add_left, inner_neg_right, hv, hwv]
  have hcone : v + w ∈ circularConeNappe (0 : V) v (Real.pi / 4) := by
    simp only [circularConeNappe, mem_ofPred_eq, sub_zero, inner_add_left, hwv, add_zero,
      real_inner_self_eq_norm_sq, hv, one_pow, hnorm, Real.cos_pi_div_four]
    nlinarith
  have hg : Real.sin (Real.pi / 4) < |⟪v, -v⟫| := by
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hv, one_pow, abs_neg, abs_one,
      Real.sin_pi_div_four]
    nlinarith [Real.sqrt_nonneg 2]
  obtain ⟨f₁, f₂, A, hdist, hsection, h₁, h₂⟩ :=
    dandelin_spheres (0 : V) v (-v) hv (by simpa only [norm_neg] using hv)
      (Real.pi / 4) (-1) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by norm_num) hg ⟨v + w, hplane, hcone⟩
  have hx : v + w ∈ coneSectionPlane (0 : V) (-v) (-1) ∩
      circularConeNappe (0 : V) v (Real.pi / 4) := ⟨hplane, hcone⟩
  rw [hsection] at hx
  exact ⟨f₁, f₂, A, hdist, h₁, h₂, hx.2⟩

end EuclideanGeometry
