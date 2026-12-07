/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.NBGammaOverdispersion

open MeasureTheory ProbabilityTheory Real
open Domains.Biology.Omics.NBGammaOverdispersion

private noncomputable def s : ℝ := 2 * log 2

private theorem hs : 0 < s := mul_pos (by norm_num) (log_pos (by norm_num))

private theorem half : exp (s / 2) = 2 := by
  rw [show s / 2 = log 2 by unfold s; ring, exp_log (by norm_num)]

private theorem full : exp s = 4 := by
  rw [show s = log 2 + log 2 by unfold s; ring, exp_add, exp_log (by norm_num)]
  norm_num

-- The effect is the shared moment fit, not a second implementation of the gamma law.
example (t : ℝ) : subjectLaw t = gammaMeasureOfMoments (exp (t / 2)) (exp t * (exp t - 1)) := rfl

-- The rate is 1/6, not the scale 6. These identities also cover totalized division at zero.
example (t : ℝ) : subjectLaw t = gammaMeasure (1 / (exp t - 1))
    (1 / (exp (t / 2) * (exp t - 1))) := by
  rw [subjectLaw, gammaMeasureOfMoments, shape, rate]

private theorem fitted : subjectLaw s = gammaMeasureOfMoments 2 12 := by
  norm_num [subjectLaw, half, full]

example : subjectLaw s = gammaMeasure (1 / 3) (1 / 6) := by
  norm_num [fitted, gammaMeasureOfMoments]

-- The raw second moment is 16, not the variance 12; the fitted mean is 2, not 1.
example : (∫ w, w ∂subjectLaw s) = 2 ∧ variance id (subjectLaw s) = 12 ∧
    (∫ w, w ^ 2 ∂subjectLaw s) = 16 := by
  rw [integral_sq_subjectLaw hs, full, fitted]
  exact ⟨integral_id_gammaMeasureOfMoments (by norm_num) (by norm_num),
    variance_id_gammaMeasureOfMoments (by norm_num) (by norm_num), by norm_num⟩

example : (∫ w, w ∂subjectLaw s) ≠ 1 := by
  rw [fitted, integral_id_gammaMeasureOfMoments (by norm_num) (by norm_num)]
  norm_num

-- A nonintegral NB size is admissible: at mean 6 and size 1/2, the variance is 78.
example : (∫ k : ℕ, (k : ℝ) ∂countKernel 3 (1 / 2) 2) = 6 ∧
    variance (fun k : ℕ => (k : ℝ)) (countKernel 3 (1 / 2) 2) = 78 := by
  norm_num [mean_countKernel, variance_countKernel]

-- Baseline 3, subject mean 2, NB size 2: Poisson 6, between 108, cell excess 72.
example : IsProbabilityMeasure (countLaw s 3 2) := isProbabilityMeasure_countLaw hs (by norm_num) 3

private theorem mean_six : (∫ k : ℕ, (k : ℝ) ∂countLaw s 3 2) = 6 := by
  norm_num [mean_countLaw hs (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) < 2), half]

example : (∫ w, variance (fun k : ℕ => (k : ℝ)) (countKernel 3 2 w) ∂subjectLaw s) = 78 ∧
    variance (fun w => ∫ n : ℕ, (n : ℝ) ∂countKernel 3 2 w) (subjectLaw s) = 108 := by
  have h := variance_components hs (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) < 2)
  norm_num [mean_six, full] at h
  exact h

private theorem var_full : variance (fun k : ℕ => (k : ℝ)) (countLaw s 3 2) = 186 := by
  rw [variance_countLaw hs (by norm_num) (by norm_num)]
  norm_num [mean_six, full]

-- Omitting the subject multiplier on the cell term would give only 132.
example : variance (fun k : ℕ => (k : ℝ)) (countLaw s 3 2) ≠ 6 + 6 ^ 2 * 3 + 6 ^ 2 / 2 := by
  norm_num [var_full]

-- With no baseline signal, both count moments vanish even though the subject effect varies.
example : (∫ k : ℕ, (k : ℝ) ∂countLaw s 0 2) = 0 ∧
    variance (fun k : ℕ => (k : ℝ)) (countLaw s 0 2) = 0 := by
  rw [variance_countLaw hs le_rfl (by norm_num), mean_countLaw hs le_rfl (by norm_num)]
  norm_num

-- At size zero the totalized kernel is a point mass, not an NB distribution of mean six.
example : countKernel 3 0 2 = Measure.dirac 0 := by
  rw [countKernel_apply (by norm_num) (by norm_num)]
  apply Measure.ext_of_singleton
  intro n
  rw [negBinomialMeasure_singleton]
  cases n <;> simp [negBinomialReal]

-- Neither parameter is positive at zero; negative log-variance gives two negative parameters.
example : subjectLaw 0 = gammaMeasure 0 0 := by norm_num [subjectLaw, gammaMeasureOfMoments]

example {t : ℝ} (ht : t < 0) : exp (t / 2) ^ 2 / (exp t * (exp t - 1)) < 0 ∧
    exp (t / 2) / (exp t * (exp t - 1)) < 0 := by
  have hg : exp t - 1 < 0 := sub_neg.mpr (exp_lt_one_iff.mpr ht)
  rw [shape, rate]
  exact ⟨div_neg_of_pos_of_neg zero_lt_one hg,
    div_neg_of_pos_of_neg zero_lt_one (mul_neg_of_pos_of_neg (exp_pos _) hg)⟩
