/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.HadwigerFinsler
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private def triangle (u x y : ℝ) (hu : u ≠ 0) (hy : y ≠ 0) : Affine.Triangle ℝ Plane := by
  let A := point 0 0
  let B := point u 0
  let C := point x y
  have hAB : A ≠ B := by
    intro h
    have h0 := congrArg (fun p : Plane ↦ p 0) h
    exact hu (by simpa [A, B, point] using h0.symm)
  have hC : C ∉ affineSpan ℝ ({A, B} : Set Plane) := by
    intro h
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
    have h1 := congrArg (fun p : Plane ↦ p 1) hr
    exact hy (by simpa [A, B, C, point, AffineMap.lineMap_apply_module] using h1.symm)
  exact ⟨![A, B, C], affineIndependent_of_ne_of_mem_of_mem_of_notMem hAB
    (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp)) hC⟩

private def rightTriangle := triangle 3 0 4 (by norm_num) (by norm_num)

private theorem rightSides : dist (rightTriangle.points 1) (rightTriangle.points 2) = 5 ∧
    dist (rightTriangle.points 2) (rightTriangle.points 0) = 4 ∧
    dist (rightTriangle.points 0) (rightTriangle.points 1) = 3 := by
  norm_num [rightTriangle, triangle, point, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq,
    Real.sqrt_eq_iff_eq_sq]

private theorem rightArea : rightTriangle.volume = 6 := by
  obtain ⟨ha, hb, hc⟩ := rightSides
  have h := rightTriangle.volume_eq_sqrt_mul_sub_mul_sub_mul_sub
    (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  rw [dist_comm (rightTriangle.points 0) (rightTriangle.points 2), ha, hb, hc] at h
  rw [h]
  norm_num [Real.sqrt_eq_iff_eq_sq]

-- The 3–4–5 triangle has area 6 and makes the alternate bound strict (24√3 < 44).
example :
    let a := dist (rightTriangle.points 1) (rightTriangle.points 2)
    let b := dist (rightTriangle.points 2) (rightTriangle.points 0)
    let c := dist (rightTriangle.points 0) (rightTriangle.points 1)
    2 * (a * b + b * c + c * a) - (a ^ 2 + b ^ 2 + c ^ 2) = 44 ∧
      4 * Real.sqrt 3 * rightTriangle.volume < 44 := by
  obtain ⟨ha, hb, hc⟩ := rightSides
  dsimp
  rw [ha, hb, hc, rightArea]
  refine ⟨by norm_num, ?_⟩
  have h : Real.sqrt 3 < (11 : ℝ) / 6 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

private noncomputable def equilateralTriangle :=
  triangle 2 1 (Real.sqrt 3) (by norm_num) (Real.sqrt_pos.2 (by norm_num)).ne'

private theorem equilateralSides :
    dist (equilateralTriangle.points 1) (equilateralTriangle.points 2) = 2 ∧
      dist (equilateralTriangle.points 2) (equilateralTriangle.points 0) = 2 ∧
      dist (equilateralTriangle.points 0) (equilateralTriangle.points 1) = 2 := by
  norm_num [equilateralTriangle, triangle, point, EuclideanSpace.dist_eq, Fin.sum_univ_two,
    Real.dist_eq, Real.sq_sqrt, Real.sqrt_eq_iff_eq_sq]

-- For side length 2, the area is √3 and both sides of the main bound are 12.
example : equilateralTriangle.volume = Real.sqrt 3 ∧
    4 * Real.sqrt 3 * equilateralTriangle.volume = 12 := by
  obtain ⟨ha, hb, hc⟩ := equilateralSides
  have h := equilateralTriangle.volume_eq_sqrt_mul_sub_mul_sub_mul_sub
    (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  rw [dist_comm (equilateralTriangle.points 0) (equilateralTriangle.points 2), ha, hb, hc] at h
  have hΔ : equilateralTriangle.volume = Real.sqrt 3 := by norm_num at h; exact h
  refine ⟨hΔ, ?_⟩
  rw [hΔ]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

-- Clients can use the equality characterization without recomputing the area.
example : 4 * Real.sqrt 3 * equilateralTriangle.volume = 12 := by
  obtain ⟨ha, hb, hc⟩ := equilateralSides
  have h := (hadwiger_finsler_inequality equilateralTriangle).2.2.mpr
    ⟨ha.trans hb.symm, hb.trans hc.symm⟩
  norm_num [ha, hb, hc] at h
  exact h

end MetaMathlibExt
