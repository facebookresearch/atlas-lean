/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Instrumentation.DopplerBroadenedLine

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

/-! # A standard-Gaussian fixture for the Doppler-broadened line -/

-- Use unit thermal variance and speed of light, and rest frequency two.
example :
    let r := 2 * √(2 * log 2)
    HasLaw (fun v : ℝ => 2 * (1 + v)) (gaussianReal 2 4) (gaussianReal 0 1) ∧
    gaussianPDFReal 2 4 (2 - r) = (1 / 2) * gaussianPDFReal 2 4 2 ∧
    gaussianPDFReal 2 4 (2 + r) = (1 / 2) * gaussianPDFReal 2 4 2 ∧
    gaussianPDFReal 2 4 (2 + r + 1) < (1 / 2) * gaussianPDFReal 2 4 2 := by
  intro r
  have hV : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ((1 : ℝ) * 1 / 1).toNNReal) (gaussianReal 0 1) := by
    simp
  have h := WantedExt.Physics.doppler_broadened_line (k := 1) (T := 1) (M := 1) (ν₀ := 2) (c := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (gaussianReal 0 1) id hV
  dsimp only at h
  have hσ : (2 : ℝ) / 1 * √(1 * 1 / 1) = 2 := by norm_num
  have hvariance : ((2 : ℝ) ^ 2).toNNReal = (4 : ℝ≥0) := by
    apply NNReal.eq
    rw [coe_toNNReal _ (sq_nonneg _)]
    norm_num
  rw [hσ, hvariance] at h
  have hhalfWidth : (2 : ℝ) / 1 * √(8 * 1 * 1 * log 2 / 1) / 2 = r := by
    calc
      _ = (2 * √(2 * log 2) * 2) / 2 := congrArg (· / 2) h.2.2
      _ = r := by dsimp [r]; ring
  have hset := h.2.1
  rw [hhalfWidth] at hset
  have hr_sq : r ^ 2 = 8 * log 2 := by
    dsimp [r]
    rw [mul_pow, sq_sqrt (by positivity)]
    ring
  have hboundary (x : ℝ) (hx : (x - 2) ^ 2 = 8 * log 2) :
      gaussianPDFReal 2 4 x = (1 / 2) * gaussianPDFReal 2 4 2 := by
    have hexponent : -((x - 2) ^ 2) / (2 * ((4 : ℝ≥0) : ℝ)) = -log 2 := by
      rw [hx]
      push_cast
      ring
    simp only [gaussianPDFReal_def, hexponent, exp_neg, exp_log (by norm_num : (0 : ℝ) < 2),
      sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, exp_zero, mul_one, one_div]
    ring
  refine ⟨?_, hboundary _ ?_, hboundary _ ?_, ?_⟩
  · simpa using h.1
  · calc
      (2 - r - 2) ^ 2 = r ^ 2 := by ring
      _ = _ := hr_sq
  · calc
      (2 + r - 2) ^ 2 = r ^ 2 := by ring
      _ = _ := hr_sq
  · apply lt_of_not_ge
    intro hx
    have hmem : 2 + r + 1 ∈ Icc (2 - r) (2 + r) := by
      rw [← hset]
      exact hx
    linarith only [(mem_Icc.mp hmem).2]
