/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.MixtilinearTouchChord
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open EuclideanGeometry
open scoped Affine RealInnerProductSpace

namespace MathlibExtTest.MixtilinearTouchChord

private abbrev E := EuclideanSpace ℝ (Fin 2)

private noncomputable def e (i : Fin 2) : E := EuclideanSpace.basisFun (Fin 2) ℝ i

private theorem norm_e (i : Fin 2) : ‖e i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one i

private theorem inner_e_ne {i j : Fin 2} (h : i ≠ j) : ⟪e i, e j⟫ = 0 := by
  rw [e, EuclideanSpace.basisFun_inner, e, EuclideanSpace.basisFun_apply]
  simp [h]

private theorem norm_axes (x y : ℝ) : ‖x • e 0 + y • e 1‖ ^ 2 = x ^ 2 + y ^ 2 := by
  have hh : (0 : Fin 2) ≠ 1 := by decide
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, inner_e_ne hh]
  simp only [norm_smul, norm_e, mul_one, mul_zero, add_zero, Real.norm_eq_abs, sq_abs]

private noncomputable def scale (i : Fin 2) : ℝˣ :=
  if i = 0 then Units.mk0 4 (by norm_num) else Units.mk0 3 (by norm_num)

private noncomputable def vertices : Fin 3 → E :=
  Fin.cons 0 (fun i : Fin 2 => (scale i : ℝ) • e i)

private theorem ind : AffineIndependent ℝ vertices := by
  apply (affineIndependent_iff_linearIndependent_vsub ℝ vertices 0).2
  let f : {i : Fin 3 // i ≠ 0} → Fin 2 := fun i => (0 : Fin 2).predAbove i.val
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    exact (Fin.succ_predAbove_zero i.property).symm.trans
      ((congrArg Fin.succ h).trans (Fin.succ_predAbove_zero j.property))
  have hLin := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent.units_smul scale
  convert hLin.comp f hf using 1
  ext i : 1
  change vertices i.val - vertices 0 = (scale (f i) : ℝ) • e (f i)
  simp only [vertices, Fin.cons_zero, sub_zero]
  have hi : (f i).succ = i.val := Fin.succ_predAbove_zero i.property
  rw [← hi, Fin.cons_succ]

private noncomputable def t : Affine.Triangle ℝ E := ⟨vertices, ind⟩

private theorem point0 : t.points 0 = (0 : E) := rfl
private theorem point1 : t.points 1 = (4 : ℝ) • e 0 := rfl
private theorem point2 : t.points 2 = (3 : ℝ) • e 1 := rfl

private noncomputable def O : E := (2 : ℝ) • e 0 + (3 / 2 : ℝ) • e 1
private noncomputable def J : E := (2 : ℝ) • (e 0 + e 1)
private noncomputable def ω : Sphere E := ⟨J, 2⟩
private noncomputable def X : E := (2 : ℝ) • e 0
private noncomputable def Y : E := (2 : ℝ) • e 1

private theorem mem_plane (a b : ℝ) : a • e 0 + b • e 1 ∈ affineSpan ℝ (Set.range t.points) := by
  let w : Fin 3 → ℝ := ![1 - a / 4 - b / 3, a / 4, b / 3]
  have hw : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_three]
    change 1 - a / 4 - b / 3 + a / 4 + b / 3 = 1
    ring
  have h := affineCombination_mem_affineSpan hw t.points
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three,
    point0, point1, point2, smul_zero, zero_add, smul_smul, smul_smul] at h
  change (a / 4 * 4) • e 0 + (b / 3 * 3) • e 1 ∈ _ at h
  have ha : a / 4 * 4 = a := by ring
  have hb : b / 3 * 3 = b := by ring
  simpa only [ha, hb] using h

private theorem dist_circum_values (i : Fin 3) : dist (t.points i) O = 5 / 2 := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num)).mp
  rw [dist_eq_norm]
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · rw [point0, O, zero_sub, norm_neg, norm_axes]
    norm_num
  · rw [point1, O]
    have h : (4 : ℝ) • e 0 - ((2 : ℝ) • e 0 + (3 / 2 : ℝ) • e 1) =
        (2 : ℝ) • e 0 + (-3 / 2 : ℝ) • e 1 := by module
    rw [h, norm_axes]
    norm_num
  · rw [point2, O]
    have h : (3 : ℝ) • e 1 - ((2 : ℝ) • e 0 + (3 / 2 : ℝ) • e 1) =
        (-2 : ℝ) • e 0 + (3 / 2 : ℝ) • e 1 := by module
    rw [h, norm_axes]
    norm_num

private theorem hcirc : t.circumcenter = O :=
  (t.eq_circumcenter_of_dist_eq (mem_plane 2 (3 / 2)) dist_circum_values).symm

private theorem hR : t.circumradius = 5 / 2 := by
  rw [← t.dist_circumcenter_eq_circumradius 0, hcirc, dist_circum_values]

private theorem side_tangent (i j : Fin 2) (hij : i ≠ j) (n : ℝ) (hn : n ≠ 0) :
    (⟨(2 : ℝ) • (e i + e j), 2⟩ : Sphere E).IsTangentAt ((2 : ℝ) • e i)
      line[ℝ, (0 : E), n • e i] := by
  let s : Sphere E := ⟨(2 : ℝ) • (e i + e j), 2⟩
  change s.IsTangentAt ((2 : ℝ) • e i) line[ℝ, (0 : E), n • e i]
  have he : (2 : ℝ) • e i - s.center = -(2 : ℝ) • e j := by
    change (2 : ℝ) • e i - (2 : ℝ) • (e i + e j) = -(2 : ℝ) • e j
    module
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_sphere, dist_eq_norm, he, norm_smul, norm_e]
    change ‖-(2 : ℝ)‖ * 1 = 2
    norm_num
  · apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨2 / n, ?_⟩
    simp [AffineMap.lineMap_apply, smul_smul, div_mul_cancel₀ _ hn]
  · intro Z hZ
    obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hZ
    rw [Sphere.mem_orthRadius_iff_inner_left]
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, sub_zero, add_zero,
      smul_smul, he, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
      inner_e_ne hij, mul_zero, sub_self]

/-- In the `3–4–5` right triangle with legs on the axes, the circle centered at `(2,2)`
of radius `2` is internally tangent to the circumcircle. The incircle center is the midpoint
`(1,1)` of its two side touchpoints. -/
example : t.incenter = (e 0 + e 1 : E) := by
  have hspan : ω.center ∈ affineSpan ℝ (Set.range t.points) := by
    change (2 : ℝ) • (e 0 + e 1) ∈ _
    rw [smul_add]
    exact mem_plane 2 2
  have hXseg : Wbtw ℝ (t.points 0) X (t.points 1) := by
    rw [point0, point1]
    exact ⟨1 / 2, by norm_num [Set.mem_Icc], by
      simp [X, AffineMap.lineMap_apply, smul_smul]; norm_num⟩
  have hYseg : Wbtw ℝ (t.points 0) Y (t.points 2) := by
    rw [point0, point2]
    exact ⟨2 / 3, by norm_num [Set.mem_Icc], by
      simp [Y, AffineMap.lineMap_apply, smul_smul]⟩
  have hX : ω.IsTangentAt X line[ℝ, t.points 0, t.points 1] := by
    rw [point0, point1]
    exact side_tangent 0 1 (by decide) 4 (by norm_num)
  have hY : ω.IsTangentAt Y line[ℝ, t.points 0, t.points 2] := by
    rw [point0, point2]
    simpa only [ω, J, Y, add_comm (e 1) (e 0)] using
      side_tangent 1 0 (by decide) 3 (by norm_num)
  have hne : X ≠ t.points 0 := by
    rw [point0, X]
    exact smul_ne_zero (by norm_num) ((norm_pos_iff.mp) (by rw [norm_e]; norm_num))
  have ht : ω.IsIntTangent t.circumsphere := by
    apply Sphere.isIntTangent_iff_dist_center.mpr
    rw [Affine.Simplex.circumsphere_center, Affine.Simplex.circumsphere_radius, hcirc, hR]
    change dist J O = 5 / 2 - 2 ∧ (0 : ℝ) ≤ 2 ∧ 0 ≤ 5 / 2
    refine ⟨?_, by norm_num, by norm_num⟩
    rw [dist_eq_norm]
    have h : J - O = (1 / 2 : ℝ) • e 1 := by unfold J O; module
    rw [h, norm_smul, norm_e]
    norm_num
  rw [t.incenter_eq_midpoint_mixtilinear_touchpoints ω X Y hspan hXseg hYseg hX hY hne ht]
  rw [midpoint, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, invOf_eq_inv, X, Y]
  module

end MathlibExtTest.MixtilinearTouchChord
