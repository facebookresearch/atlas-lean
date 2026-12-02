/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.MethylationAgeClock

/-! # Calibration, prediction and fitting tests for the methylation age clock -/

open Domains.Biology.Omics.MethylationAgeClock Set
open MathlibExt.Probability.Statistics.ElasticNet

namespace DomainsTest.Biology.Omics.MethylationAgeClock

example : calibrate humanAdultAge 0 = -Real.log 21 := by norm_num [humanAdultAge, calibrate]
example : calibrate humanAdultAge 20 = 0 := by norm_num [humanAdultAge, calibrate]
example : calibrate humanAdultAge 41 = 1 := by norm_num [humanAdultAge, calibrate]
example : uncalibrate humanAdultAge 0 = 20 := by norm_num [humanAdultAge]
example : uncalibrate humanAdultAge 1 = 41 := by norm_num [humanAdultAge, uncalibrate]

-- Below the birth score, the inverse can be negative but never reaches minus one.
example : uncalibrate 20 (-Real.log 42) = -(1 / 2 : ℝ) := by
  have h : 0 ≤ Real.log 42 := Real.log_nonneg (by norm_num)
  norm_num [uncalibrate, neg_nonpos.mpr h, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 42)]

example : uncalibrate 20 (-Real.log 42) ∈ Ioo (-1) 0 := by
  refine ⟨neg_one_lt_uncalibrate (by norm_num) _, (uncalibrate_neg_iff (by norm_num)).mpr ?_⟩
  exact neg_lt_neg (Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num))

example : HasDerivAt (calibrate 20) (1 / 21) 20 := by
  convert hasDerivAt_calibrate (a := (20 : ℝ)) (t := 20) (by norm_num) using 1
  norm_num

example : HasDerivAt (uncalibrate 20) 21 0 := by
  convert hasDerivAt_uncalibrate 20 0 using 1
  norm_num

-- Changing the age of adulthood changes both the slope and the predicted age.
example : calibrate 15 31 = 1 ∧ uncalibrate 15 1 = 31 := by
  norm_num [calibrate, uncalibrate]

-- Restriction to nonnegative ages has a closed lower endpoint; the extended inverse sends
-- the endpoint itself to birth, rather than to a strictly prenatal age.
example : uncalibrate 20 (-Real.log 21) = 0 := by
  convert uncalibrate_calibrate (a := 20) (t := 0) (by norm_num) (by norm_num) using 2
  norm_num [calibrate]

noncomputable section

-- Two sites with opposite effects: the score is one; predictions and residuals are in years.
private def profile : Fin 2 → ℝ := ![1 / 2, 1]
private def model : ℝ × (Fin 2 → ℝ) := (1, ![-2, 1])

example : dnamAge 20 model profile = 41 := by
  norm_num [dnamAge, uncalibrate, linearScore, dotProduct, model, profile, Fin.sum_univ_two]

example : ageAcceleration 20 model profile 44 = -3 := by
  norm_num [ageAcceleration, dnamAge, uncalibrate, linearScore, dotProduct, model, profile, Fin.sum_univ_two]

-- A genuine fit: a single null profile at age 41 has score 1, and its minimizing intercept
-- is not shrunk despite a nonzero penalty. This uses the chronological-age training interface.
example : IsClockFit (N := 1) (P := 1) 20 2 (1 / 2) (fun _ _ => ⟨0, by norm_num [mem_Icc]⟩)
    (fun _ => ⟨41, by norm_num⟩) (1, fun _ => 0) := by
  refine ⟨by decide, by norm_num, by norm_num, by norm_num [mem_Icc], ?_⟩
  rw [isMinOn_iff]
  intro θ _
  norm_num [elasticNetObjective, elasticNetPenalty, linearScore, dotProduct, calibrate, Fin.sum_univ_one]
  positivity

-- A nonempty cohort and a positive ridge weight do not suffice when the adult age is zero.
example {N P : ℕ} (X : Fin N → Fin P → Icc (0 : ℝ) 1) (age : Fin N → Ici (0 : ℝ))
    (θ : ℝ × (Fin P → ℝ)) : ¬ IsClockFit 0 2 (1 / 2) X age θ :=
  fun h => (lt_irrefl (0 : ℝ)) h.2.1

-- Attainment needs no rank assumption: with one sample, three arbitrary measured sites,
-- and any nonnegative chronological age, there is exactly one joint intercept-and-slope fit.
example (x : Fin 3 → Icc (0 : ℝ) 1) (t : Ici (0 : ℝ)) :
    ∃! θ, IsClockFit (N := 1) 20 2 (1 / 2) (fun _ => x) (fun _ => t) θ :=
  existsUnique_isClockFit (by decide) (by norm_num) (by norm_num) (by norm_num [mem_Ico]) _ _

end

end DomainsTest.Biology.Omics.MethylationAgeClock
