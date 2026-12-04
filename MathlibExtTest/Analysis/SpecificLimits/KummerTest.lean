/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecificLimits.Kummer
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Tests for Kummer's convergence and divergence criteria
-/

open Filter
open scoped BigOperators

private theorem reciprocal_unit_tendsto :
    Tendsto (fun n : ℕ ↦ ∑ _j ∈ Finset.Icc 1 n, (1 : ℝ) / 1) atTop atTop := by
  simpa using (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem not_summable_unit : ¬ Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ ↦ zero_le_one)).2
  simpa using (tendsto_natCast_atTop_atTop (R := ℝ))

-- The auxiliary weights may have a negative initial term. The lower bound is attained on the tail.
private theorem geometric_half_summable : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) := by
  let z (n : ℕ) : ℝ := if n = 0 then -1 else 1
  have hz : ∀ᶠ n in atTop, 0 < z n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [z, hn.ne']
  refine summable_of_kummer _ z (fun _ ↦ by positivity) hz ⟨1, by norm_num, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hratio : (1 / 2 : ℝ) ^ n / (1 / 2 : ℝ) ^ (n + 1) = 2 := by
    rw [pow_succ]
    field_simp
  have hzn : z n = 1 := by simp [z, hn.ne']
  have hzsucc : z (n + 1) = 1 := by simp [z]
  rw [hzn, hzsucc, hratio]
  norm_num

-- The uniform negative bound is attained exactly.
private theorem geometric_two_not_summable : ¬ Summable (fun n : ℕ ↦ (2 : ℝ) ^ n) := by
  refine not_summable_of_kummer_of_uniform_negative_bound _ (fun _ ↦ 1)
    (fun _ ↦ by positivity) (Eventually.of_forall fun _ ↦ zero_lt_one)
    reciprocal_unit_tendsto ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards with n
  have hratio : (2 : ℝ) ^ n / (2 : ℝ) ^ (n + 1) = 1 / 2 := by
    rw [pow_succ]
    field_simp
  norm_num [hratio]

-- Unit terms and weights have balance zero. The series diverges, and the strict witness fails.
private theorem zero_balance : (¬ Summable (fun _ : ℕ ↦ (1 : ℝ))) ∧
    (∀ᶠ _ : ℕ in atTop, (1 : ℝ) * (1 / 1) - 1 ≤ 0) ∧
    (¬ ∃ d : ℝ, 0 < d ∧ ∀ᶠ _ : ℕ in atTop, (1 : ℝ) * (1 / 1) - 1 ≤ -d) := by
  refine ⟨not_summable_unit, Eventually.of_forall fun _ ↦ by norm_num, ?_⟩
  rintro ⟨d, hd, h⟩
  obtain ⟨_, hzero⟩ := h.exists
  norm_num at hzero
  linarith

-- With zero terms the strict upper bound and the reciprocal divergence both hold, but the series
-- sums to zero. Real division at zero makes positivity of the terms significant.
private theorem zero_terms : (¬ ∀ n : ℕ, 0 < (fun _ : ℕ ↦ (0 : ℝ)) n) ∧
    (∀ᶠ n : ℕ in atTop, (1 : ℝ) * ((fun _ : ℕ ↦ (0 : ℝ)) n / 0) - 1 ≤ -1) ∧
    Tendsto (fun n : ℕ ↦ ∑ _j ∈ Finset.Icc 1 n, (1 : ℝ) / 1) atTop atTop ∧
    Summable (fun _ : ℕ ↦ (0 : ℝ)) := by
  exact ⟨fun h ↦ (lt_irrefl 0) (h 0), Eventually.of_forall fun _ ↦ by norm_num,
    reciprocal_unit_tendsto, summable_zero⟩

-- Negative weights can give a uniform positive lower bound for the divergent unit series.
private theorem negative_weights : (¬ ∀ᶠ n : ℕ in atTop, 0 < -(n : ℝ)) ∧
    (∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ -(n : ℝ) * (1 / 1) - -((n + 1 : ℕ) : ℝ)) ∧
    ¬ Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine ⟨?_, Eventually.of_forall fun n ↦ ?_, not_summable_unit⟩
  · intro h
    obtain ⟨n, hn⟩ := h.exists
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))) hn
  · push_cast
    linarith
