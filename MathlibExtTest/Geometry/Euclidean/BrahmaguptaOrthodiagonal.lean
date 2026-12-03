/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.BrahmaguptaOrthodiagonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for Brahmagupta's theorem -/

open EuclideanGeometry
open scoped RealInnerProductSpace

namespace MathlibExt.Geometry.Euclidean

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def pt (x y : ℝ) : Plane := !₂[x, y]

private theorem pt_ne_of_fst_ne {x y u v : ℝ} (h : x ≠ u) : pt x y ≠ pt u v :=
  fun he ↦ h (congrArg (fun p : Plane ↦ p 0) he)

private theorem pt_ne_of_snd_ne {x y u v : ℝ} (h : y ≠ v) : pt x y ≠ pt u v :=
  fun he ↦ h (congrArg (fun p : Plane ↦ p 1) he)

private theorem dist_sq_pt (x y u v : ℝ) : dist (pt x y) (pt u v) ^ 2 = (x - u) ^ 2 + (y - v) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, pt]

-- The midpoint is (-1,-2); the side BC points along (1,-1/2).
-- Compute their dot product without the theorem being tested.
example : ⟪midpoint ℝ (pt (-2) 0) (pt 0 (-4)) -ᵥ pt 0 0, pt 1 0 -ᵥ pt 0 (1 / 2)⟫ = 0 := by
  norm_num [midpoint_eq_smul_add, vsub_eq_sub, pt, PiLp.inner_apply, Fin.sum_univ_two,
    invOf_eq_inv, real_inner_comm]

-- A symmetric square gives the same zero dot product by an independent computation.
example : ⟪midpoint ℝ (pt (-1) 0) (pt 0 (-1)) -ᵥ pt 0 0, pt 1 0 -ᵥ pt 0 1⟫ = 0 := by
  norm_num [midpoint_eq_smul_add, vsub_eq_sub, pt, PiLp.inner_apply, Fin.sum_univ_two,
    invOf_eq_inv, real_inner_comm]

-- Exercise the public theorem on the asymmetric example, including its hypotheses.
example : ⟪midpoint ℝ (pt (-2) 0) (pt 0 (-4)) -ᵥ pt 0 0, pt 1 0 -ᵥ pt 0 (1 / 2)⟫ = 0 := by
  apply inner_midpoint_vsub_side_eq_zero_of_orthodiagonal
  · have h : AffineMap.lineMap (pt (-2) 0) (pt 1 0) (2 / 3 : ℝ) = pt 0 0 := by
      ext i
      fin_cases i <;> norm_num [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, pt]
    rw [← h, sbtw_lineMap_iff]
    exact ⟨pt_ne_of_fst_ne (by norm_num), by norm_num⟩
  · have h : AffineMap.lineMap (pt 0 (1 / 2)) (pt 0 (-4)) (1 / 9 : ℝ) = pt 0 0 := by
      ext i
      fin_cases i <;> norm_num [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, pt]
    rw [← h, sbtw_lineMap_iff]
    exact ⟨pt_ne_of_snd_ne (by norm_num), by norm_num⟩
  · rw [cospherical_def]
    refine ⟨pt (-1 / 2) (-7 / 4), Real.sqrt (85 / 16), ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      (apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
       rw [Real.sq_sqrt (by norm_num), dist_sq_pt]
       norm_num)
  · norm_num [vsub_eq_sub, pt, PiLp.inner_apply, Fin.sum_univ_two, real_inner_comm]

end

end MathlibExt.Geometry.Euclidean
