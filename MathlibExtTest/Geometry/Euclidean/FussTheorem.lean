/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Euclidean.FussTheorem
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Fuss's theorem

The circles in the example have distinct centers. The inner radius is `1`, the square of
the outer radius is `45/16`, and the square of the distance between the centers is `5/16`.
-/

noncomputable section

open Affine AffineSubspace EuclideanGeometry EuclideanGeometry.Sphere
open scoped Affine EuclideanSpace RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private theorem dist_sq_coords (x y u v : ℝ) :
    dist (pt x y) (pt u v) ^ 2 = (x - u) ^ 2 + (y - v) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private def a : Plane := pt (-2) 0
private def b : Plane := pt 1 0
private def c : Plane := pt 1 (3 / 2)
private def d : Plane := pt (-(1 / 5)) (12 / 5)
private def cross : Plane := pt (2 / 5) (6 / 5)
private def innerCircle : Sphere Plane := ⟨pt 0 1, 1⟩
private noncomputable def outerCircle : Sphere Plane := ⟨pt (-(1 / 2)) (3 / 4), Real.sqrt (45 / 16)⟩

private theorem vertices_distinct : Function.Injective ![a, b, c, d] := by
  intro i j h
  have h₀ := congrArg (fun p : Plane ↦ p 0) h
  have h₁ := congrArg (fun p : Plane ↦ p 1) h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (norm_num [a, b, c, d, pt] at h₀; done)
    | norm_num [a, b, c, d, pt] at h₁

private theorem ac_cross : Sbtw ℝ a cross c := by
  apply sbtw_iff_mem_image_Ioo_and_ne.mpr
  refine ⟨⟨4 / 5, by constructor <;> norm_num, ?_⟩,
    vertices_distinct.ne (by decide : (0 : Fin 4) ≠ 2)⟩
  ext i
  fin_cases i <;> norm_num [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, a, c, cross, pt]

private theorem bd_cross : Sbtw ℝ b cross d := by
  apply sbtw_iff_mem_image_Ioo_and_ne.mpr
  refine ⟨⟨1 / 2, by constructor <;> norm_num, ?_⟩,
    vertices_distinct.ne (by decide : (1 : Fin 4) ≠ 3)⟩
  ext i
  fin_cases i <;> norm_num [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, b, d, cross, pt]

private theorem mem_outer {x y : ℝ}
    (h : (x + 1 / 2) ^ 2 + (y - 3 / 4) ^ 2 = 45 / 16) : pt x y ∈ outerCircle := by
  apply mem_sphere.mpr
  apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  change dist (pt x y) (pt (-(1 / 2)) (3 / 4)) ^ 2 = (Real.sqrt (45 / 16)) ^ 2
  rw [dist_sq_coords, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 45 / 16), sub_neg_eq_add]
  exact h

private theorem contact_of_coordinates {a b : Plane} {x y z : ℝ}
    (h : x ^ 2 + (y - 1) ^ 2 = 1) (hz : z ∈ Set.Icc 0 1)
    (hpt : AffineMap.lineMap a b z = pt x y)
    (h₁ : ⟪(a - pt x y), (pt x y - pt 0 1)⟫ = 0)
    (h₂ : ⟪(b - pt x y), (pt x y - pt 0 1)⟫ = 0) :
    ∃ t, innerCircle.IsTangentAt t line[ℝ, a, b] ∧ Wbtw ℝ a t b := by
  have hmem : pt x y ∈ innerCircle := by
    apply mem_sphere.mpr
    apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
    change dist (pt x y) (pt 0 1) ^ 2 = 1 ^ 2
    simpa [dist_sq_coords] using h
  exact ⟨pt x y, ⟨hmem, mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨z, hpt⟩,
    affineSpan_le.mpr (Set.pair_subset (mem_orthRadius_iff_inner_left.mpr h₁)
      (mem_orthRadius_iff_inner_left.mpr h₂))⟩, ⟨z, hz, hpt⟩⟩

private theorem bicentric_fixture_inc : innerCircle.IsQuadrilateralIncircle a b c d := by
  refine ⟨by norm_num [innerCircle], ?_, ?_, ?_, ?_⟩
  · apply contact_of_coordinates (x := 0) (y := 0) (z := 2 / 3)
    all_goals norm_num [a, b, pt, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
      PiLp.sub_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ext i
    fin_cases i <;> norm_num [a, b, pt, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
  · apply contact_of_coordinates (x := 1) (y := 1) (z := 2 / 3)
    all_goals norm_num [b, c, pt, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
      PiLp.sub_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ext i
    fin_cases i <;> norm_num [b, c, pt, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
  · apply contact_of_coordinates (x := 3 / 5) (y := 9 / 5) (z := 1 / 3)
    all_goals norm_num [c, d, pt, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
      PiLp.sub_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ext i
    fin_cases i <;> norm_num [c, d, pt, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
  · apply contact_of_coordinates (x := -(4 / 5)) (y := 8 / 5) (z := 1 / 3)
    all_goals norm_num [d, a, pt, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
      PiLp.sub_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ext i
    fin_cases i <;> norm_num [d, a, pt, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]

example : let x := dist innerCircle.center outerCircle.center
    x < outerCircle.radius ∧ (outerCircle.radius ^ 2 - x ^ 2) ^ 2 =
      2 * innerCircle.radius ^ 2 * (outerCircle.radius ^ 2 + x ^ 2) := by
  exact fuss_center_dist_and_radius_identity vertices_distinct (mem_outer (by norm_num))
    (mem_outer (by norm_num)) (mem_outer (by norm_num)) (mem_outer (by norm_num))
    ac_cross bd_cross bicentric_fixture_inc

example : let x := dist innerCircle.center outerCircle.center
    1 / (outerCircle.radius - x) ^ 2 + 1 / (outerCircle.radius + x) ^ 2 = 1 ∧
      Real.sqrt 2 ≤ outerCircle.radius := by
  have h := fuss_theorem vertices_distinct (mem_outer (by norm_num))
    (mem_outer (by norm_num)) (mem_outer (by norm_num)) (mem_outer (by norm_num))
    ac_cross bd_cross bicentric_fixture_inc
  simpa only [innerCircle, one_pow, div_one, mul_one] using h

example : 0 < dist innerCircle.center outerCircle.center := by
  have h : dist innerCircle.center outerCircle.center ^ 2 = 5 / 16 := by
    change dist (pt 0 1) (pt (-(1 / 2)) (3 / 4)) ^ 2 = 5 / 16
    norm_num [dist_sq_coords]
  by_contra! hn
  have he : dist innerCircle.center outerCircle.center = 0 := le_antisymm hn dist_nonneg
  norm_num [he] at h
