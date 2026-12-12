/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.InnerProductSpace.LineProjectionGap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum.RealSqrt

open InnerProductSpace LineProjectionGap Real
open scoped RealInnerProductSpace

-- Lebl II, Exercise 8.2.6(a,b): the two operator norms are those of the prescribed vectors.
example {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    ∃ A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n), ∃ B : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      (∀ t, A t = t • a) ∧ (∀ x, B x = ⟪b, x⟫_ℝ) ∧ ‖A‖ = ‖a‖ ∧ ‖B‖ = ‖b‖ :=
  ⟨_, _, ContinuousLinearMap.toSpanSingleton_apply ℝ a, innerSL_apply_apply ℝ b,
    ContinuousLinearMap.norm_toSpanSingleton a, innerSL_apply_norm ℝ b⟩

-- Nonorthogonal directions: the operator gap is 4/5, not the length of the shorter chord.
example : let u : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let v : EuclideanSpace ℝ (Fin 2) := !₂[3/5, 4/5]
    ‖(ℝ ∙ u).starProjection - (ℝ ∙ v).starProjection‖ = 4/5 := by
  intro u v
  have hu : ‖u‖ = 1 := by norm_num [u, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hv : ‖v‖ = 1 := by norm_num [v, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [(projection_norm hu hv).1]
  norm_num [u, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Real.sqrt_eq_iff_eq_sq]

-- Reversing the generator of a line gives zero gap. The unique minimizing coefficient is −1.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E) (hu : ‖u‖ = 1) :
    let g := ‖(ℝ ∙ u).starProjection - (ℝ ∙ -u).starProjection‖
    g = 0 ∧ (∀ t : ℝ, ‖u - t • (-u)‖ = g ↔ t = -1) := by
  have hv : ‖-u‖ = 1 := by simpa using hu
  refine ⟨?_, ?_⟩
  · rw [(projection_norm hu hv).1]; simp [inner_neg_right, hu]
  · simpa [inner_neg_left, real_inner_self_eq_norm_sq, hu] using (least_residual hu hv).2

-- Orthogonal unit vectors attain the upper comparison constant: the shorter chord has length √2.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ⟪u, v⟫_ℝ = 0) :
    min ‖u - v‖ ‖u + v‖ = √2 * ‖(ℝ ∙ u).starProjection - (ℝ ∙ v).starProjection‖ := by
  have hg : ‖(ℝ ∙ u).starProjection - (ℝ ∙ v).starProjection‖ = 1 := by
    rw [(projection_norm hu hv).1]; simp [h]
  have ha : ‖u + v‖ = √2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mp
    rw [norm_add_sq_real, hu, hv, h, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hs : ‖u - v‖ = √2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mp
    rw [norm_sub_sq_real, hu, hv, h, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [hg, ha, hs, min_self, mul_one]
