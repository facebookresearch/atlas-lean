/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Euclidean.BrocardPoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

/-! Plain-import checks for the Brocard angle and the equilateral case. -/

open Complex
open scoped EuclideanGeometry RealInnerProductSpace ComplexConjugate

private lemma corner_ratio (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.cos (InnerProductGeometry.angle u v) / Real.sin (InnerProductGeometry.angle u v) =
      ⟪u, v⟫ / √(⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ * ⟪u, v⟫) := by
  rw [← InnerProductGeometry.sin_angle_mul_norm_mul_norm u v,
    ← InnerProductGeometry.cos_angle_mul_norm_mul_norm u v,
    mul_div_mul_right _ _ (mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv))]

/-- The right triangle with vertices `0, 1, I` has Brocard angle with cotangent `2`. -/
example : ∃ K L : ℂ, ∠ L 0 I = ∠ K 0 1 ∧
    ∠ K 0 1 = ∠ K 1 I ∧ ∠ K 1 I = ∠ K I 0 ∧
    Real.cos (∠ K 0 1) / Real.sin (∠ K 0 1) = 2 := by
  have htri : AffineIndependent ℝ ![(0 : ℂ), 1, I] := by
    rw [affineIndependent_iff_not_collinear_set]
    intro h
    obtain ⟨z, hz⟩ := (collinear_iff_of_mem (by simp : (0 : ℂ) ∈ ({0, 1, I} : Set ℂ))).mp h
    obtain ⟨r, hr⟩ := hz 1 (by simp)
    obtain ⟨s, hs⟩ := hz I (by simp)
    have e₁ : r * z.re = 1 := by simpa using (congrArg Complex.re hr).symm
    have e₂ : r * z.im = 0 := by simpa using (congrArg Complex.im hr).symm
    have e₃ : s * z.im = 1 := by simpa using (congrArg Complex.im hs).symm
    have hr0 : r ≠ 0 := by intro h'; simp [h'] at e₁
    simp [(mul_eq_zero.mp e₂).resolve_left hr0] at e₃
  have hdim : Module.finrank ℝ ℂ = 2 := by
    simpa using Module.finrank_eq_card_basis Complex.orthonormalBasisOneI.toBasis
  obtain ⟨K, L, ⟨_, hK₁, hK₂, _⟩, _, hL, hcot, _⟩ :=
    EuclideanGeometry.exists_brocard_points hdim (0 : ℂ) 1 I htri
  refine ⟨K, L, hL, hK₁, hK₂, ?_⟩
  have hne : I ≠ 1 := by intro h; simpa using congrArg Complex.im h
  have hnorm : ‖I - 1‖ ^ 2 = (2 : ℝ) := by
    rw [Complex.sq_norm]
    norm_num [normSq_apply, sub_re, sub_im]
  have hnorm' : ‖1 - I‖ ^ 2 = (2 : ℝ) := by rw [norm_sub_rev, hnorm]
  have hA : Real.cos (∠ I (0 : ℂ) 1) / Real.sin (∠ I (0 : ℂ) 1) = 0 := by
    simp only [EuclideanGeometry.angle, vsub_eq_sub, sub_zero]
    rw [corner_ratio I 1 I_ne_zero one_ne_zero]
    norm_num [Complex.inner, mul_re, mul_im]
  have hB : Real.cos (∠ (0 : ℂ) 1 I) / Real.sin (∠ (0 : ℂ) 1 I) = 1 := by
    simp only [EuclideanGeometry.angle, vsub_eq_sub, zero_sub]
    rw [corner_ratio _ _ (neg_ne_zero.mpr one_ne_zero) (sub_ne_zero.mpr hne)]
    norm_num [Complex.inner, mul_re, mul_im, sub_re, sub_im, hnorm]
  have hC : Real.cos (∠ (1 : ℂ) I 0) / Real.sin (∠ (1 : ℂ) I 0) = 1 := by
    simp only [EuclideanGeometry.angle, vsub_eq_sub, zero_sub]
    rw [corner_ratio _ _ (sub_ne_zero.mpr hne.symm) (neg_ne_zero.mpr I_ne_zero)]
    norm_num [Complex.inner, mul_re, mul_im, sub_re, sub_im, hnorm']
  simpa only [hA, hB, hC, zero_add, one_add_one_eq_two] using hcot

/-- The equilateral clause is available directly in the real coordinate plane. -/
example (A B C : EuclideanSpace ℝ (Fin 2)) (h : AffineIndependent ℝ ![A, B, C])
    (h₁ : dist C B = dist A C) (h₂ : dist A C = dist B A) :
    ∃ K : EuclideanSpace ℝ (Fin 2),
      K = ((1 / 3 : ℝ) • (B -ᵥ A) + (1 / 3 : ℝ) • (C -ᵥ A)) +ᵥ A ∧
      ∠ K A B = Real.pi / 6 := by
  obtain ⟨K, _, _, _, _, _, he⟩ :=
    EuclideanGeometry.exists_brocard_points finrank_euclideanSpace_fin A B C h
  exact ⟨K, (he h₁ h₂).2⟩
