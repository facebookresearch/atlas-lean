/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SampleMedianInterval
import Mathlib.Tactic.NormNum

/-! # Examples for the sample median interval -/

open MetaMathlibExt MathlibExt.Probability.Statistics.Measurement

private def sortedSample (i : Fin 4) : ℝ := 2 * (i.val : ℝ)

private theorem sortedSample_mono : Monotone sortedSample := by
  intro i j hij
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Fin.le_iff_val_le_val.mp hij)) (by norm_num)

-- The given order is 2, 0, 6, 4: the raw middle positions are not the two medians.
private def sample : Fin 4 → ℝ :=
  sortedSample ∘ (Equiv.swap 0 1).trans (Equiv.swap 2 3)

private theorem orderStatistic_sample (i : Fin 4) : orderStatistic sample i = sortedSample i := by
  let σ : Equiv.Perm (Fin 4) := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
  have h := congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := sortedSample) (σ := σ)) i
  rw [Tuple.sort_eq_refl_iff_monotone.mpr sortedSample_mono] at h
  exact h

private theorem minimizes_sample_iff (m : ℝ) :
    (∀ t : ℝ, (∑ i, |sample i - m|) ≤ ∑ i, |sample i - t|) ↔ 2 ≤ m ∧ m ≤ 4 := by
  rw [forall_sum_abs_sub_le_iff_mem_median_interval, Set.mem_Icc, lowerMedian, upperMedian,
    orderStatistic_sample, orderStatistic_sample]
  norm_num [sortedSample]

-- Interior and both endpoints minimize on the unsorted sample.
example : ∀ t : ℝ, (∑ i, |sample i - 3|) ≤ ∑ i, |sample i - t| :=
  (minimizes_sample_iff 3).2 (by norm_num)

example : ∀ t : ℝ, (∑ i, |sample i - 2|) ≤ ∑ i, |sample i - t| :=
  (minimizes_sample_iff 2).2 (by norm_num)

example : ∀ t : ℝ, (∑ i, |sample i - 4|) ≤ ∑ i, |sample i - t| :=
  (minimizes_sample_iff 4).2 (by norm_num)

-- Points on either side of the median interval are not minimizers.
example : ¬ (∀ t : ℝ, (∑ i, |sample i - 1|) ≤ ∑ i, |sample i - t|) := by
  rw [minimizes_sample_iff]
  norm_num

example : ¬ (∀ t : ℝ, (∑ i, |sample i - 5|) ≤ ∑ i, |sample i - t|) := by
  rw [minimizes_sample_iff]
  norm_num

-- Repeated observations are retained; with all entries equal there is only one minimizer.
example (a m : ℝ) :
    (∀ t : ℝ, (∑ _ : Fin 3, |a - m|) ≤ ∑ _ : Fin 3, |a - t|) ↔ m = a := by
  simpa only [Set.mem_Icc, lowerMedian, upperMedian, orderStatistic, le_antisymm_iff, and_comm]
    using forall_sum_abs_sub_le_iff_mem_median_interval (fun _ : Fin 3 => a) m

-- There is no middle index for an empty sample: every candidate gives the empty sum.
example (x : Fin 0 → ℝ) (m t : ℝ) : (∑ i, |x i - m|) = ∑ i, |x i - t| := by
  simp
