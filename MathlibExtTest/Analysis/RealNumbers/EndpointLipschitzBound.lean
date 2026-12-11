/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealNumbers.EndpointLipschitzBound

/-! # Interior height, degenerate constants and signed extremizers -/

open Set Real
open scoped NNReal

namespace EndpointLipschitzBoundTest

-- At a quarter of the interval the pointwise bound improves the uniform bound by a factor of two.
example {f : ℝ → ℝ} (hf : LipschitzOnWith 4 f (Icc 0 1)) (h₀ : f 0 = 0) (h₁ : f 1 = 0) :
    |f (1 / 4)| ≤ 1 := by
  have h := abs_le_tent_of_zero_endpoints hf h₀ h₁ (x := 1 / 4) (by norm_num [mem_Icc])
  norm_num at h ⊢
  exact h

-- The envelope still holds for K = 0, where the uniqueness clause is not applicable.
example {f : ℝ → ℝ} (hf : LipschitzOnWith 0 f (Icc 0 1)) (h₀ : f 0 = 0) (h₁ : f 1 = 0) :
    f (1 / 3) = 0 := by
  have h := abs_le_tent_of_zero_endpoints hf h₀ h₁ (x := 1 / 3) (by norm_num [mem_Icc])
  simpa using h

-- Attainment anywhere fixes the location and forces the same signed value on both slopes.
example {f : ℝ → ℝ} (hf : LipschitzOnWith 4 f (Icc 0 1)) (h₀ : f 0 = 0) (h₁ : f 1 = 0)
    {x : ℝ} (hx : x ∈ Icc 0 1) (he : |f x| = 2) :
    x = 1 / 2 ∧ f (1 / 4) = f (3 / 4) := by
  obtain ⟨hm, hs⟩ := (abs_eq_half_iff_midpoint_and_signed_tent (by norm_num) hf h₀ h₁ hx).mp
    (by norm_num [he])
  refine ⟨hm, ?_⟩
  have hq : (1 / 4 : ℝ) ∈ Icc 0 1 := by norm_num [mem_Icc]
  have ht : (3 / 4 : ℝ) ∈ Icc 0 1 := by norm_num [mem_Icc]
  rcases hs with h | h <;> rw [h hq, h ht] <;> norm_num

-- The converse recognizes the negative tent just as it recognizes the positive one.
private def negTent (x : ℝ) := -min x (1 - x)

private lemma negTent_lip : LipschitzOnWith 1 negTent (Icc 0 1) := by
  have hr : LipschitzWith 1 (fun x : ℝ ↦ 1 - x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, show 1 - x - (1 - y) = -(x - y) by ring,
      abs_neg, le_refl]
  have ht := (LipschitzWith.id (α := ℝ)).min hr
  apply LipschitzOnWith.of_dist_le_mul
  intro x _ y _
  simpa only [negTent, Real.dist_eq, neg_sub_neg, abs_sub_comm (min y (1 - y)) (min x (1 - x)),
    max_self, id_eq] using ht.dist_le_mul x y

example : |negTent (1 / 2)| = (1 : ℝ) / 2 := by
  apply (abs_eq_half_iff_midpoint_and_signed_tent (K := 1) (by norm_num) negTent_lip
    (by norm_num [negTent]) (by norm_num [negTent]) (by norm_num [mem_Icc])).mpr
  exact ⟨rfl, Or.inr fun y _ ↦ by simp [negTent]⟩

end EndpointLipschitzBoundTest
