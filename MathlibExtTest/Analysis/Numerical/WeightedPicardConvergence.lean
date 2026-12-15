/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.WeightedPicardConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Topology Function

private def weight (i : ℕ) : ℝ := i
private noncomputable def average (u : ℕ → ℝ) (i : ℕ) : ℝ := (u i + weight i) / 2

private theorem weight_nonneg (i : ℕ) : 0 ≤ weight i := Nat.cast_nonneg i

private theorem average_contract (u v : ℕ → ℝ) (C : ℝ)
    (bound : ∀ i, dist (u i) (v i) ≤ C * weight i) (i : ℕ) :
    dist (average u i) (average v i) ≤ ((1 / 2 : ℝ) * C) * weight i := by
  have eqn : average u i - average v i = (1 / 2 : ℝ) * (u i - v i) := by
    unfold average
    ring
  rw [Real.dist_eq, eqn, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using bound i) (by norm_num)

private theorem first_step (i : ℕ) :
    dist (average (fun _ ↦ 0) i) 0 = (1 / 2 : ℝ) * weight i := by
  rw [Real.dist_eq, sub_zero]
  unfold average
  rw [zero_add, abs_of_nonneg (div_nonneg (weight_nonneg i) (by norm_num))]
  ring

-- The chosen orbit has no finite uniform bound on its first displacement.
example (M : ℝ) : ∃ i : ℕ, M < dist (average (fun _ ↦ 0) i) 0 := by
  obtain ⟨i, hi⟩ := exists_nat_gt (2 * M)
  refine ⟨i, ?_⟩
  rw [first_step, weight]
  linarith

-- The iteration converges to a nonzero, spatially unbounded fixed state.
example (i : ℕ) : Tendsto (fun n ↦ (average^[n]) (fun _ ↦ 0) i) atTop (𝓝 (weight i)) := by
  obtain ⟨u, _, limit, _, unique⟩ := exists_fixed_of_weighted_picard (X := fun _ : ℕ ↦ ℝ)
    average weight (fun _ ↦ 0) (q := 1 / 2) (E := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun a b C _ h ↦ average_contract a b C h) (fun j ↦ (first_step j).le)
  have fixed : average weight = weight := by
    funext j
    unfold average
    ring
  have exactState : weight = u := unique weight fixed ⟨1, zero_le_one, fun j ↦ by
    rw [dist_comm, Real.dist_eq, sub_zero, abs_of_nonneg (weight_nonneg j), one_mul]⟩
  rw [exactState]
  exact limit i
