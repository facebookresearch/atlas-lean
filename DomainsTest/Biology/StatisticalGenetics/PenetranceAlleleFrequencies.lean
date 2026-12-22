/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.PenetranceAlleleFrequencies
import Mathlib.Tactic.NormNum

open StatisticalGenetics.Penetrance

-- A zero population count totalizes the log of the *whole* ratio, not each log separately.
example : Real.log (estimate (1 / 2) (1 / 2) 0) = 0 ∧
    Real.log (1 / 2) + Real.log (1 / 2) - Real.log 0 < 0 := by
  constructor
  · simp [estimate]
  · have h : Real.log (1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
    rw [Real.log_zero]; linarith

-- The three samples in supplemental §4.6's worked example, without the half-count adjustment.
example : estimate (97 / 52660) (10 / 20000) (3 / 600000) = 485 / 2633 := by
  norm_num [estimate]

-- Independent empirical proportions need not be coherent population event probabilities.
example : 1 < estimate (1 / 2) (3 / 4) (1 / 8) := by norm_num [estimate]

-- A boundary in the population model: all the carriers, and only the carriers, are cases.
example {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] {A : Set Ω} (hm : MeasurableSet A) (ha : P A ≠ 0) :
    estimate (P.real A) ((ProbabilityTheory.cond P A).real A) (P.real A) = 1 := by
  rw [(population_identity_and_bounds P hm hm ha).1]
  simp only [MeasureTheory.Measure.real, ProbabilityTheory.cond_apply_self ha
    (MeasureTheory.measure_ne_top P A), ENNReal.toReal_one]

-- The graph's unadjusted interval and the paper's implemented interval are different objects.
example : logInterval (fun _ ↦ 1) (fun _ ↦ 5) 2 = {1} := by
  simp [logInterval]

-- The half-count adjustment still gives finite, nonzero limits when no carriers were observed.
example : 0 < (adjustedLimits (fun _ ↦ 10) (fun _ ↦ 0) 2).1 :=
  (adjustedLimits_bounds _ _ (by norm_num)).1

-- With one failure and no successes in each cohort, the S10 center shift is negative.
example : (adjustedLimits (fun _ ↦ 1) (fun _ ↦ 0) 0).1 =
    min 1 (Real.exp (Real.log (1 / 3) - 2 / 3)) := by
  norm_num [adjustedLimits, estimate]

-- A zero-width interval identifies precisely the center on the original scale.
example {π : ℝ} (hπ : 0 < π) (m : ℝ) :
    π ∈ Set.Icc (Real.exp (m - 0)) (Real.exp (m + 0)) ↔ m = Real.log π := by
  rw [mem_exp_interval_iff hπ, abs_nonpos_iff, sub_eq_zero]
