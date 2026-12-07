/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.SteinerLehmus
import MathlibExt.Geometry.Euclidean.AngleBisector
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open EuclideanGeometry InnerProductSpace
open scoped RealInnerProductSpace
open MathlibExt.Geometry.Euclidean

namespace MathlibExtTest.SteinerLehmus

private abbrev E := EuclideanSpace ℝ (Fin 3)

private noncomputable def basisVec (i : Fin 3) : E := EuclideanSpace.basisFun (Fin 3) ℝ i

private noncomputable def fixture (w : Fin 3 → ℝˣ) : Affine.Triangle ℝ E :=
  ⟨fun i => (w i : ℝ) • basisVec i,
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent.units_smul w).affineIndependent⟩

private theorem squared_side (w : Fin 3 → ℝˣ) {i j : Fin 3} (h : i ≠ j) :
    dist ((fixture w).points i) ((fixture w).points j) ^ 2 = (w i : ℝ) ^ 2 + (w j : ℝ) ^ 2 := by
  have hin : ⟪basisVec i, basisVec j⟫ = 0 := by
    rw [basisVec, EuclideanSpace.basisFun_inner, basisVec, EuclideanSpace.basisFun_apply]
    simp [h]
  have hnorm (k : Fin 3) : ‖basisVec k‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one k
  change ‖(w i : ℝ) • basisVec i - (w j : ℝ) • basisVec j‖ ^ 2 = _
  simp [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hnorm, real_inner_smul_left,
    real_inner_smul_right, hin, sq_abs]

private noncomputable def foot (t : Affine.Triangle ℝ E) (σ : Equiv.Perm (Fin 3)) : E :=
  let X := t.points (σ 0)
  let Y := t.points (σ 1)
  let Z := t.points (σ 2)
  AffineMap.lineMap Y Z (dist X Y / (dist X Y + dist X Z))

private theorem foot_spec (t : Affine.Triangle ℝ E) (σ : Equiv.Perm (Fin 3)) :
    let X := t.points (σ 0)
    let Y := t.points (σ 1)
    let Z := t.points (σ 2)
    Sbtw ℝ Y (foot t σ) Z ∧ ∠ Y X (foot t σ) = ∠ (foot t σ) X Z := by
  dsimp only
  let X := t.points (σ 0)
  let Y := t.points (σ 1)
  let Z := t.points (σ 2)
  have hXY : 0 < dist X Y := dist_pos.mpr fun h =>
    (by decide : (0 : Fin 3) ≠ 1) (σ.injective (t.independent.injective h))
  have hXZ : 0 < dist X Z := dist_pos.mpr fun h =>
    (by decide : (0 : Fin 3) ≠ 2) (σ.injective (t.independent.injective h))
  have hYZ : Y ≠ Z := fun h => (by decide : (1 : Fin 3) ≠ 2)
    (σ.injective (t.independent.injective h))
  have htri : AffineIndependent ℝ
      (fun i : Fin 3 => if i = 0 then X else if i = 1 then Y else Z) := by
    convert t.independent.comp_embedding σ.toEmbedding using 1
    funext i
    fin_cases i <;> rfl
  let q := dist X Y / (dist X Y + dist X Z)
  have hq0 : 0 < q := div_pos hXY (add_pos hXY hXZ)
  have hq1 : q < 1 := (div_lt_one (add_pos hXY hXZ)).2 (lt_add_of_pos_right _ hXZ)
  have hb : Sbtw ℝ Y (foot t σ) Z := sbtw_lineMap_iff.mpr ⟨hYZ, hq0, hq1⟩
  refine ⟨hb, MetaMathlibExt.angle_bisector_converse_general X Y Z _ htri hb.wbtw ?_⟩
  change dist Y (AffineMap.lineMap Y Z q) / dist (AffineMap.lineMap Y Z q) Z = _
  rw [dist_left_lineMap, dist_lineMap_right, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hq0, abs_of_pos (sub_pos.mpr hq1)]
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  apply (div_eq_div_iff (mul_ne_zero h1q (dist_ne_zero.mpr hYZ)) hXZ.ne').mpr
  dsimp [q]
  field_simp [(add_pos hXY hXZ).ne']
  ring

private noncomputable def firstFoot (t : Affine.Triangle ℝ E) : E := foot t (Equiv.swap 0 1)
private noncomputable def secondFoot (t : Affine.Triangle ℝ E) : E := foot t (Equiv.swap 0 2)

private theorem bisector_length_iff (t : Affine.Triangle ℝ E) :
    dist (t.points 1) (firstFoot t) = dist (t.points 2) (secondFoot t) ↔
      dist (t.points 0) (t.points 1) = dist (t.points 0) (t.points 2) := by
  obtain ⟨hD, haD⟩ := foot_spec t (Equiv.swap 0 1)
  obtain ⟨hE, haE⟩ := foot_spec t (Equiv.swap 0 2)
  exact steiner_lehmus t (firstFoot t) (secondFoot t)
    (by simpa [firstFoot, Equiv.swap_apply_def] using hD)
    (by simpa [firstFoot, Equiv.swap_apply_def] using haD)
    (by simpa [secondFoot, Equiv.swap_apply_def] using hE)
    (by simpa [secondFoot, Equiv.swap_apply_def] using haE)

/-- The three unit coordinate vectors form an equilateral triangle, and its two internal angle
bisectors have equal lengths. -/
example : let t := fixture (fun _ => 1)
    dist (t.points 1) (firstFoot t) = dist (t.points 2) (secondFoot t) := by
  dsimp only
  apply (bisector_length_iff _).mpr
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, squared_side _ (by decide : (0 : Fin 3) ≠ 1),
    squared_side _ (by decide : (0 : Fin 3) ≠ 2)]

private noncomputable def stretchedScale (i : Fin 3) : ℝˣ :=
  if i = 0 then 1 else if i = 1 then Units.mk0 2 (by norm_num) else Units.mk0 3 (by norm_num)

/-- Scaling the coordinate vectors by one, two and three gives squared side lengths five and
ten at vertex zero. The two internal bisectors at the other vertices have different lengths. -/
example : let t := fixture stretchedScale
    dist (t.points 1) (firstFoot t) ≠ dist (t.points 2) (secondFoot t) := by
  dsimp only
  intro h
  have he := congrArg (fun x : ℝ => x ^ 2) ((bisector_length_iff _).mp h)
  rw [squared_side _ (by decide : (0 : Fin 3) ≠ 1),
    squared_side _ (by decide : (0 : Fin 3) ≠ 2)] at he
  norm_num [stretchedScale] at he

end MathlibExtTest.SteinerLehmus
