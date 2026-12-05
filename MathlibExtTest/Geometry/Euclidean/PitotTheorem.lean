/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Euclidean.PitotTheorem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for Pitot's theorem

An isosceles trapezoid with bases of lengths `4` and `1` and legs of length `5/2`
has an incircle by the converse. A `4` by `2` rectangle has no incircle.
-/

open EuclideanGeometry EuclideanGeometry.Sphere

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private theorem dist_sq_pt (x y u v : ℝ) :
    dist (pt x y) (pt u v) ^ 2 = (x - u) ^ 2 + (y - v) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [pt, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private theorem dist_pt_of_sq {x y u v r : ℝ} (hr : 0 ≤ r)
    (h : (x - u) ^ 2 + (y - v) ^ 2 = r ^ 2) : dist (pt x y) (pt u v) = r :=
  (sq_eq_sq₀ dist_nonneg hr).mp ((dist_sq_pt x y u v).trans h)

private theorem sbtw_pt_of_interpolation {x₁ y₁ x₂ y₂ x y t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (h₁₂ : x₁ ≠ x₂) (hx : t * (x₂ - x₁) + x₁ = x) (hy : t * (y₂ - y₁) + y₁ = y) :
    Sbtw ℝ (pt x₁ y₁) (pt x y) (pt x₂ y₂) := by
  have hmap : AffineMap.lineMap (pt x₁ y₁) (pt x₂ y₂) t = pt x y := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hx
    · exact hy
  rw [← hmap, sbtw_lineMap_iff]
  exact ⟨fun h ↦ h₁₂ (congrArg (fun p : Plane ↦ p (0 : Fin 2)) h), ht₀, ht₁⟩

example : ∃ s : Sphere Plane, 0 < s.radius ∧ s.IsQuadrilateralIncircle
    (pt (-2) 0) (pt 2 0) (pt (1 / 2) 2) (pt (-(1 / 2)) 2) := by
  have hac : Sbtw ℝ (pt (-2) 0) (pt 0 (8 / 5)) (pt (1 / 2) 2) :=
    sbtw_pt_of_interpolation (t := 4 / 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hbd : Sbtw ℝ (pt 2 0) (pt 0 (8 / 5)) (pt (-(1 / 2)) 2) :=
    sbtw_pt_of_interpolation (t := 4 / 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hab : dist (pt (-2) 0) (pt 2 0) = 4 := dist_pt_of_sq (by norm_num) (by norm_num)
  have hbc : dist (pt 2 0) (pt (1 / 2) 2) = 5 / 2 :=
    dist_pt_of_sq (by norm_num) (by norm_num)
  have hcd : dist (pt (1 / 2) 2) (pt (-(1 / 2)) 2) = 1 :=
    dist_pt_of_sq (by norm_num) (by norm_num)
  have hda : dist (pt (-(1 / 2)) 2) (pt (-2) 0) = 5 / 2 :=
    dist_pt_of_sq (by norm_num) (by norm_num)
  obtain ⟨s, hs⟩ := (exists_quadrilateralIncircle_iff_opposite_dist_add_eq hac hbd).mpr (by
    rw [hab, hbc, hcd, hda]
    norm_num)
  exact ⟨s, hs.radius_pos, hs⟩

example : ¬ ∃ s : Sphere Plane, s.IsQuadrilateralIncircle
    (pt 0 0) (pt 4 0) (pt 4 2) (pt 0 2) := by
  rintro ⟨s, hs⟩
  have h := hs.opposite_dist_add_eq
  have hab : dist (pt 0 0) (pt 4 0) = 4 := dist_pt_of_sq (by norm_num) (by norm_num)
  have hbc : dist (pt 4 0) (pt 4 2) = 2 := dist_pt_of_sq (by norm_num) (by norm_num)
  have hcd : dist (pt 4 2) (pt 0 2) = 4 := dist_pt_of_sq (by norm_num) (by norm_num)
  have hda : dist (pt 0 2) (pt 0 0) = 2 := dist_pt_of_sq (by norm_num) (by norm_num)
  rw [hab, hbc, hcd, hda] at h
  norm_num at h
