/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Queueing.BusyPeriodTransformRoot
import Mathlib.Probability.Distributions.Bernoulli

/-! # A service law with an atom at zero and non-unit mean -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

private noncomputable abbrev coin := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
private def service (b : Bool) : ℝ := if b then 1 else 0

private lemma average (f : Bool → ℝ) : (∫ b, f b ∂coin) = (f true + f false) / 2 := by
  rw [integral_bernoulliMeasure]
  norm_num [smul_eq_mul]; ring

-- For rate one and s = log(2) - 1/4, the unique root is 3/4. This service law has no density.
example (x : ℝ) (hx : x ∈ Icc 0 1) :
    x = mgf service coin (-(log 2 - 1 / 4 + 1 - x)) ↔ x = 3 / 4 := by
  have hmean : (∫ b, service b ∂coin) = 1 / 2 := by rw [average]; norm_num [service]
  have hs : 0 < log 2 - 1 / 4 := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hroot := existsUnique_busy_period_transform_root (P := coin) (B := service)
    Integrable.of_finite (Filter.Eventually.of_forall fun b ↦ by cases b <;> norm_num [service])
    (by rw [hmean]; norm_num) (rate := 1) (by norm_num) (by rw [hmean]; norm_num) hs
  simp only [one_mul] at hroot
  have hthree : (3 / 4 : ℝ) = mgf service coin (-(log 2 - 1 / 4 + 1 - 3 / 4)) := by
    rw [show log 2 - 1 / 4 + 1 - 3 / 4 = log 2 by ring, mgf, average]
    norm_num [service, exp_neg, exp_log]
  exact ⟨fun h ↦ hroot.unique ⟨hx, h⟩ ⟨by constructor <;> norm_num, hthree⟩,
    fun h ↦ h ▸ hthree⟩
