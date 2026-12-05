/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.OrthicTriangle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Tactic.NormNum

open EuclideanGeometry InnerProductGeometry
open scoped RealInnerProductSpace

namespace MathlibExtTest.OrthicTriangle

private abbrev E := EuclideanSpace ℝ (Fin 3)

private noncomputable def e (i : Fin 3) : E := EuclideanSpace.basisFun (Fin 3) ℝ i

private theorem inner_e_ne {i j : Fin 3} (h : i ≠ j) : ⟪e i, e j⟫ = 0 := by
  rw [e, EuclideanSpace.basisFun_inner, e, EuclideanSpace.basisFun_apply]
  simp [h]

private theorem norm_e (i : Fin 3) : ‖e i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one i

private noncomputable def fixture (w : Fin 3 → ℝˣ) : Affine.Triangle ℝ E :=
  ⟨fun i => (w i : ℝ) • e i,
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent.units_smul w).affineIndependent⟩

private theorem fixture_angle_lt (w : Fin 3 → ℝˣ) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∠ ((fixture w).points j) ((fixture w).points i) ((fixture w).points k) < Real.pi / 2 := by
  change InnerProductGeometry.angle ((w j : ℝ) • e j - (w i : ℝ) • e i)
    ((w k : ℝ) • e k - (w i : ℝ) • e i) < Real.pi / 2
  rw [← not_le, ← inner_nonpos_iff_pi_div_two_le_angle, not_le]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_e_ne hjk, inner_e_ne hij.symm, inner_e_ne hik, real_inner_self_eq_norm_sq,
    mul_zero, sub_zero, sub_neg_eq_add, zero_add, zero_sub]
  rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs]
  exact pow_pos (abs_pos.mpr (Units.ne_zero (w i))) 2

private theorem fixture_acute (w : Fin 3 → ℝˣ) : (fixture w).AcuteAngled :=
  fun _ _ _ h₁₂ h₁₃ h₂₃ => fixture_angle_lt w h₁₂.symm h₂₃ h₁₃

private noncomputable def scale (i : Fin 3) : ℝˣ :=
  if i = 0 then 1 else if i = 1 then Units.mk0 2 (by norm_num) else Units.mk0 3 (by norm_num)

/-- The points on the three coordinate axes at distances one, two and three from the origin
make an acute triangle. Its orthocenter is the incenter of the triangle of altitude feet. -/
example : let t := fixture scale
    let s := t.orthicTriangle (fixture_acute scale)
    t.orthocenter = s.incenter ∧ t.orthocenter ∈ s.interior ∧
      s.points 1 = t.altitudeFoot 1 := by
  dsimp only
  have h := (fixture scale).orthocenter_eq_orthicTriangle_incenter (fixture_acute scale)
  refine ⟨h, ?_, (fixture scale).orthicTriangle_points (fixture_acute scale) 1⟩
  rw [h]
  exact Affine.Simplex.incenter_mem_interior _

private noncomputable def rightPoints : Fin 3 → E :=
  Fin.cons 0 (fun i : Fin 2 => e i.castSucc)

private theorem rightIndependent : AffineIndependent ℝ rightPoints := by
  apply (affineIndependent_iff_linearIndependent_vsub ℝ rightPoints 0).2
  let f : {i : Fin 3 // i ≠ 0} → Fin 2 := fun i => (0 : Fin 2).predAbove i.val
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    exact (Fin.succ_predAbove_zero i.property).symm.trans
      ((congrArg Fin.succ h).trans (Fin.succ_predAbove_zero j.property))
  have he : LinearIndependent ℝ e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent
  convert (he.comp Fin.castSucc (Fin.castSucc_injective 2)).comp f hf using 1
  ext i : 1
  change rightPoints i.val - rightPoints 0 = e (f i).castSucc
  simp only [rightPoints, Fin.cons_zero, sub_zero]
  have hi : (f i).succ = i.val := Fin.succ_predAbove_zero i.property
  rw [← hi, Fin.cons_succ]

private noncomputable def rightTriangle : Affine.Triangle ℝ E :=
  ⟨rightPoints, rightIndependent⟩

/-- The origin and the first two coordinate vectors form a right triangle, so they do not
satisfy the acuteness hypothesis. -/
example : ¬ rightTriangle.AcuteAngled := by
  intro h
  have he : ∠ (rightTriangle.points 1) (rightTriangle.points 0) (rightTriangle.points 2) =
      Real.pi / 2 := by
    change InnerProductGeometry.angle (e 0 - 0) (e 1 - 0) = Real.pi / 2
    rw [sub_zero, sub_zero, ← inner_eq_zero_iff_angle_eq_pi_div_two]
    exact inner_e_ne (by decide)
  exact (not_lt_of_ge he.ge) (h 1 0 2 (by decide) (by decide) (by decide))

end MathlibExtTest.OrthicTriangle
