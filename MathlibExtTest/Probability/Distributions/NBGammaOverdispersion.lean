/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.NBGammaOverdispersion

open MeasureTheory ProbabilityTheory Real
open MathlibExt.Probability.Distributions.NBGammaOverdispersion

private noncomputable def s : ℝ := 2 * log 2

private theorem hs : 0 < s := mul_pos (by norm_num) (log_pos (by norm_num))

private theorem half : exp (s / 2) = 2 := by
  rw [show s / 2 = log 2 by unfold s; ring, exp_log (by norm_num)]

private theorem full : exp s = 4 := by
  rw [show s = log 2 + log 2 by unfold s; ring, exp_add, exp_log (by norm_num)]
  norm_num

-- The rate is 1/6, not the scale 6. The second raw moment is 16, not the variance 12.
example : subjectLaw s = gammaMeasure (1 / 3) (1 / 6) := by
  norm_num [subjectLaw, shape, rate, half, full]

example : (∫ w, w ∂subjectLaw s) = 2 ∧ variance id (subjectLaw s) = 12 ∧
    (∫ w, w ^ 2 ∂subjectLaw s) = 16 := by
  norm_num [mean_subjectLaw hs, variance_subjectLaw hs, secondMoment_subjectLaw hs, half, full]

-- Normalizing the subject effect to mean one would change the marginal count mean.
example : (∫ w, w ∂subjectLaw s) ≠ 1 := by norm_num [mean_subjectLaw hs, half]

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

-- Zero log-variance is a limit of the model, not a valid positive shape/rate gamma fit.
example : ¬ (0 < shape 0 ∧ 0 < rate 0) := by norm_num [shape, rate]
