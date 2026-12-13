/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.RadicalAxis
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

/-! # Tests for the radical axis -/

open scoped Affine
open EuclideanGeometry EuclideanGeometry.Sphere

noncomputable section

namespace RadicalAxisTests

private def firstSphere : Sphere ℝ := ⟨0, 2⟩
private def secondSphere : Sphere ℝ := ⟨4, 1⟩

private theorem real_centers_ne : firstSphere.center ≠ secondSphere.center := by
  norm_num [firstSphere, secondSphere]

-- Unequal radii move the axis point away from the midpoint, toward the second center.
private theorem real_axis_point_eq : radicalAxisPoint firstSphere secondSphere = (19 / 8 : ℝ) := by
  norm_num [radicalAxisPoint_eq_lineMap, firstSphere, secondSphere, AffineMap.lineMap_apply_module',
    Real.norm_eq_abs, smul_eq_mul]

example : (19 / 8 : ℝ) ∈ line[ℝ, (0 : ℝ), 4] := by
  have h := radicalAxisPoint_mem_line firstSphere secondSphere
  rw [real_axis_point_eq] at h
  simpa only [firstSphere, secondSphere] using h

private def oppositeRadius : Sphere ℝ := ⟨0, -2⟩
private def differentRadius : Sphere ℝ := ⟨0, 1⟩

-- The concentric criterion uses squared radii, including for Mathlib's signed radii.
example : firstSphere.power 5 = oppositeRadius.power 5 := by
  apply (power_eq_power_iff_of_center_eq (s := firstSphere) (t := oppositeRadius) rfl 5).mpr
  norm_num [firstSphere, oppositeRadius]

example : firstSphere.power 5 ≠ differentRadius.power 5 := by
  intro h
  have hs := (power_eq_power_iff_of_center_eq (s := firstSphere) (t := differentRadius) rfl 5).mp h
  norm_num [firstSphere, differentRadius] at hs

example : (19 / 8 : ℝ) ∈ radicalAxis firstSphere secondSphere := by
  rw [mem_radicalAxis_iff real_centers_ne]
  norm_num [firstSphere, secondSphere, power, Real.dist_eq]

example : ¬ (2 : ℝ) ∈ radicalAxis firstSphere secondSphere := by
  rw [mem_radicalAxis_iff real_centers_ne]
  norm_num [firstSphere, secondSphere, power, Real.dist_eq]

-- A dimension equation suffices; callers need not provide a `FiniteDimensional` instance.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {s t : Sphere E} (hc : s.center ≠ t.center)
    {x y : E} (hxy : x ≠ y) (hxs : x ∈ s) (hxt : x ∈ t) (hys : y ∈ s) (hyt : y ∈ t) :
    radicalAxis s t = line[ℝ, x, y] :=
  radicalAxis_eq_line_of_mem hdim hc hxy hxs hxt hys hyt

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def point (x y : ℝ) : Plane :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x else y)

private theorem dist_sq_point (a b c d : ℝ) :
    dist (point a b) (point c d) ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [point, Real.norm_eq_abs, sq_abs]

private def leftCircle : Sphere Plane := ⟨point (-3) 0, 5⟩
private def rightCircle : Sphere Plane := ⟨point 3 0, 5⟩

-- The intersections are (0, 4) and (0, -4), not the centers or the midpoint.
example : radicalAxis leftCircle rightCircle = line[ℝ, point 0 4, point 0 (-4)] := by
  have hc : leftCircle.center ≠ rightCircle.center := by
    intro h
    have h0 := congrArg (fun p : Plane ↦ p (0 : Fin 2)) h
    change (-3 : ℝ) = 3 at h0
    norm_num at h0
  have hp : point 0 4 ≠ point 0 (-4) := by
    intro h
    have h1 := congrArg (fun p : Plane ↦ p (1 : Fin 2)) h
    change (4 : ℝ) = -4 at h1
    norm_num at h1
  have hl : 0 ≤ leftCircle.radius := by norm_num [leftCircle]
  have hr : 0 ≤ rightCircle.radius := by norm_num [rightCircle]
  apply radicalAxis_eq_line_of_mem (finrank_euclideanSpace_fin (𝕜 := ℝ)) hc hp
  · rw [← power_eq_zero_iff_mem_sphere hl]
    norm_num [leftCircle, power, dist_sq_point]
  · rw [← power_eq_zero_iff_mem_sphere hr]
    norm_num [rightCircle, power, dist_sq_point]
  · rw [← power_eq_zero_iff_mem_sphere hl]
    norm_num [leftCircle, power, dist_sq_point]
  · rw [← power_eq_zero_iff_mem_sphere hr]
    norm_num [rightCircle, power, dist_sq_point]

end RadicalAxisTests
