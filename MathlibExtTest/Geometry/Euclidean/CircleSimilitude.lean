/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Euclidean.CircleSimilitude
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the centers of similitude

The test spheres have centers at `0` and `3` and radii `2` and `1`.
The positive homothety has center `6`; the negative one has center `2`.
The planar counterparts have a common tangent at `(2, 0)`.
-/

open AffineMap EuclideanGeometry EuclideanGeometry.Sphere
open scoped RealInnerProductSpace

private def firstSphere : Sphere ℝ := ⟨0, 2⟩
private def secondSphere : Sphere ℝ := ⟨3, 1⟩

private theorem hexternal : externalSimilitudeCenter firstSphere secondSphere = 6 := by
  rw [externalSimilitudeCenter_eq_lineMap, lineMap_apply_ring']
  norm_num [firstSphere, secondSphere]

private theorem hinternal : internalSimilitudeCenter firstSphere secondSphere = 2 := by
  rw [internalSimilitudeCenter_eq_lineMap, lineMap_apply_ring']
  norm_num [firstSphere, secondSphere]

example : internalSimilitudeCenter (E := ℝ) firstSphere (⟨3, 2⟩ : Sphere ℝ) = 3 / 2 := by
  have hm := internalSimilitudeCenter_eq_midpoint (E := ℝ) (s := firstSphere)
    (t := (⟨3, 2⟩ : Sphere ℝ)) (by norm_num [firstSphere]) rfl
  rw [hm, midpoint, invOf_eq_inv, lineMap_apply_ring']
  norm_num [firstSphere]

example : homothety (6 : ℝ) (1 / 2 : ℝ) '' (firstSphere : Set ℝ) = (secondSphere : Set ℝ) := by
  apply (homothety_image_eq_iff_similitude (E := ℝ) (s := firstSphere) (t := secondSphere)
    (z := 6) (k := 1 / 2) (by norm_num [firstSphere]) (by norm_num [secondSphere])
    (by norm_num) (by norm_num)).2
  exact Or.inl ⟨hexternal.symm, by norm_num [firstSphere, secondSphere]⟩

example : homothety (2 : ℝ) (-(1 / 2 : ℝ)) '' (firstSphere : Set ℝ) = (secondSphere : Set ℝ) := by
  apply (homothety_image_eq_iff_similitude (E := ℝ) (s := firstSphere) (t := secondSphere)
    (z := 2) (k := -(1 / 2)) (by norm_num [firstSphere]) (by norm_num [secondSphere])
    (by norm_num) (by norm_num)).2
  exact Or.inr ⟨hinternal.symm, by norm_num [firstSphere, secondSphere]⟩

-- The signed ratio cannot be paired with the other center.
example : homothety (6 : ℝ) (-(1 / 2 : ℝ)) '' (firstSphere : Set ℝ) ≠ (secondSphere : Set ℝ) := by
  intro h
  rcases (homothety_image_eq_iff_similitude (E := ℝ) (s := firstSphere) (t := secondSphere)
    (z := 6) (k := -(1 / 2)) (by norm_num [firstSphere]) (by norm_num [secondSphere])
    (by norm_num) (by norm_num)).1 h with ⟨_, hbad⟩ | ⟨hbad, _⟩
  · norm_num [firstSphere, secondSphere] at hbad
  · rw [hinternal] at hbad
    norm_num at hbad

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]
private def firstCircle : Sphere Plane := ⟨pt 0 0, 2⟩
private def secondCircle : Sphere Plane := ⟨pt 3 0, 1⟩
private def contact : Plane := pt 2 0
private def vertical : Plane := pt 0 1
private noncomputable def commonLine : AffineSubspace ℝ Plane :=
  AffineSubspace.mk' contact (ℝ ∙ vertical)

private theorem isTangent_commonLine (s : Sphere Plane) (hs : contact ∈ s)
    (horth : ⟪vertical, contact -ᵥ s.center⟫ = 0) : s.IsTangent commonLine := by
  refine ⟨contact, hs, ?_, ?_⟩
  · rw [commonLine, AffineSubspace.mem_mk', vsub_self]
    exact Submodule.zero_mem _
  · intro q hq
    rw [commonLine, AffineSubspace.mem_mk'] at hq
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hq
    rw [mem_orthRadius_iff_inner_left, ← hk, real_inner_smul_left, horth, mul_zero]

private theorem firstCircle_tangent : firstCircle.IsTangent commonLine := by
  apply isTangent_commonLine
  · change dist (pt 2 0) (pt 0 0) = 2
    rw [EuclideanSpace.dist_eq]
    norm_num [pt, Fin.sum_univ_two, Real.dist_eq]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  · norm_num [vertical, contact, firstCircle, pt, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two, vsub_eq_sub]

private theorem secondCircle_tangent : secondCircle.IsTangent commonLine := by
  apply isTangent_commonLine
  · change dist (pt 2 0) (pt 3 0) = 1
    rw [EuclideanSpace.dist_eq]
    norm_num [pt, Fin.sum_univ_two, Real.dist_eq]
  · norm_num [vertical, contact, secondCircle, pt, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two, vsub_eq_sub]

private theorem planar_external : externalSimilitudeCenter firstCircle secondCircle = pt 6 0 := by
  rw [externalSimilitudeCenter_eq_lineMap, lineMap_apply]
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [firstCircle, secondCircle, pt, vsub_eq_sub, vadd_eq_add]

private theorem planar_internal : internalSimilitudeCenter firstCircle secondCircle = pt 2 0 := by
  rw [internalSimilitudeCenter_eq_lineMap, lineMap_apply]
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [firstCircle, secondCircle, pt, vsub_eq_sub, vadd_eq_add]

private theorem external_notMem_line : externalSimilitudeCenter firstCircle secondCircle ∉
    commonLine := by
  intro h
  rw [planar_external, commonLine, AffineSubspace.mem_mk'] at h
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp h
  have hx := congrArg (fun p : Plane ↦ p (0 : Fin 2)) hk
  norm_num [contact, vertical, pt, vsub_eq_sub] at hx

example : internalSimilitudeCenter firstCircle secondCircle = pt 2 0 ∧
    internalSimilitudeCenter firstCircle secondCircle ∈ commonLine := by
  refine ⟨planar_internal, ?_⟩
  apply Or.resolve_left ?_ external_notMem_line
  apply external_or_internalSimilitudeCenter_mem_of_isTangent (E := Plane)
    _ _ _ _ _ firstCircle_tangent secondCircle_tangent
  · simp [Plane]
  · rw [commonLine, AffineSubspace.direction_mk', finrank_span_singleton]
    intro h
    have hz := congrArg (fun p : Plane ↦ p (1 : Fin 2)) h
    norm_num [vertical, pt] at hz
  · norm_num [firstCircle]
  · norm_num [secondCircle]
  · norm_num [firstCircle, secondCircle]
