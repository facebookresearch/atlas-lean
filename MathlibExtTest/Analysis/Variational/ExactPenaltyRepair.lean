/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Variational.ExactPenaltyRepair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set

namespace MathlibExtTest.Analysis.Variational

open MathlibExt.Analysis.Variational

private noncomputable def rayBudget (x : ℝ) : ℝ := if 0 < x then 0 else max 1 (-x)

private theorem ray_repair (x δ : ℝ) (hδ : 0 < δ) :
    ∃ y ∈ Ioi (0 : ℝ), dist y x < rayBudget x + δ := by
  by_cases hx : 0 < x
  · exact ⟨x, hx, by simpa [rayBudget, hx] using hδ⟩
  · refine ⟨δ / 2, half_pos hδ, ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ δ / 2 - x), rayBudget, ite_eq_right hx]
    linarith [le_max_right (1 : ℝ) (-x)]

-- Lower bounds transfer even though the repair budget is not attained at -1.
example : (∀ f : ℝ → ℝ, LipschitzWith 1 f → ∀ b : ℝ, (∀ y ∈ Ioi (0 : ℝ), b ≤ f y) →
    ∀ x, b ≤ f x + rayBudget x) ∧ ¬ ∃ y ∈ Ioi (0 : ℝ), dist y (-1) ≤ rayBudget (-1) := by
  refine ⟨approx_repair_iff_penalty_lower_bounds.mp ray_repair, ?_⟩
  rintro ⟨y, hy, hd⟩
  change 0 < y at hy
  norm_num [rayBudget, Real.dist_eq] at hd
  linarith [(abs_le.mp hd).2]

private theorem singleton_repair (x δ : ℝ) (hδ : 0 < δ) :
    ∃ y ∈ ({0} : Set ℝ), dist y x < |x| + δ := by
  exact ⟨0, rfl, by simpa [Real.dist_eq] using lt_add_of_pos_right |x| hδ⟩

private theorem neg_lip : LipschitzWith 1 (fun x : ℝ => -x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rw [show -x - -y = -(x - y) by linarith, abs_neg]

-- The critical multiplier leaves an infeasible minimizer, but any larger one excludes it.
example : IsMinOn (fun x : ℝ => -x + 1 * |x|) univ 1 ∧
    ∀ p : ℝ, 1 < p → ¬ IsMinOn (fun x : ℝ => -x + p * |x|) univ 1 := by
  constructor
  · refine isMinOn_iff.mpr fun y _ => ?_
    norm_num
    linarith [le_abs_self y]
  · intro p hp h
    have hzero : ∀ x : ℝ, |x| = 0 ↔ x ∈ ({0} : Set ℝ) := by simp
    have hm := (isMinOn_penalized_iff_feasible_min singleton_repair abs_nonneg hzero
      neg_lip hp 1).mp h
    exact one_ne_zero hm.1

end MathlibExtTest.Analysis.Variational
