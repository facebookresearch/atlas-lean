/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.PredictiveCodingAmplification
import Mathlib.Tactic.NormNum

/-! # Checks for the infinite-depth predictive-coding update -/

open Domains.Biology.Neuroscience.PredictiveCodingAmplification Real

-- A zero time multiplier is a genuine mode. It still carries a nonzero time-zero profile.
private theorem zeroMultiplier : IsSolution (1 / 4 : ℂ) 0 (1 / 4) (planeWave 0 π) := by
  have e := amplification_endpoints (1 / 4) 0 (1 / 4) π (by simp)
  have eq : (0 : ℂ) = amplification (1 / 4) 0 (1 / 4) π := by rw [e]; norm_num
  simpa using (planeWave_isSolution_iff (1 / 4) 0 (1 / 4) π (by norm_num) (by norm_num) 0).mpr eq

private theorem negativeLayerAtTimeZero : planeWave 0 π 0 (-1) = -1 := by
  simp [planeWave, Complex.exp_neg, Complex.exp_pi_mul_I]

-- Strictly damped interior frequency vs. a true all-pass prediction endpoint, both with b ≠ 0.
example : ‖amplification (1 / 4) (1 / 3) (1 / 4) (π / 2)‖ < 1 := by
  have hi : π / 2 ∈ Set.Icc (-π) π := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have bound := (all_modes_le_one_iff (a := 1 / 4) (b := 1 / 3) (l := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num) _ hi
  refine lt_of_le_of_ne bound ?_
  intro he
  have hc := (norm_eq_one_iff (a := 1 / 4) (b := 1 / 3) (l := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hi).mp he
  norm_num at hc

example (θ : ℝ) (hθ : θ ∈ Set.Icc (-π) π) : ‖amplification 1 (1 / 3) 0 θ‖ = 1 := by
  apply (all_modes_eq_one_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr _ θ hθ
  simp

-- The complex value at a non-endpoint detects a swap of the forward and backward phases.
private theorem quarterTurn : amplification (1 / 2) (1 / 3) (1 / 4) (π / 2) =
    -3 / 20 - Complex.I / 5 := by
  simp only [amplification, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  apply (div_eq_iff ?_).mpr
  · push_cast
    linear_combination (1 / 15 : ℂ) * Complex.I_mul_I
  · intro h
    have e := congrArg Complex.re h
    norm_num [Complex.mul_re, Complex.mul_im, div_eq_mul_inv] at e

-- Equality at a mixed threshold includes the negative Nyquist endpoint, with sign -1.
private theorem mixedThreshold : amplification (1 / 4) (1 / 3) (3 / 4) (-π) = -1 :=
  amplification_endpoints_of_sum_one (by norm_num) (by norm_num) (by simp)

-- The remaining checks use real, rather than complexified, trajectories.
example : ∃ u : ℕ → ℤ → ℝ, IsSolution 1 (1 / 3) (1 / 3) u ∧
    (∀ j, |u 0 j| = 1) ∧ Filter.Tendsto (fun n ↦ |u n (-7)|) Filter.atTop Filter.atTop := by
  obtain ⟨_, u, _, hsol, _, hinit, hgrows⟩ :=
    exists_growing_alternating (a := 1) (b := 1 / 3) (l := 1 / 3) (by norm_num) (by norm_num)
  exact ⟨u, hsol, hinit, hgrows (-7)⟩

-- A concrete real recurrence above threshold, checked directly at a negative layer: q = -3/2.
example : let u := fun (n : ℕ) (j : ℤ) ↦ (-3 / 2 : ℝ) ^ n * (-1) ^ j
    u 2 (-1) = (1 / 3) * u 2 (-2) + u 1 (-2) + (1 - 1 / 3 - 1 / 3 - 1) * u 1 (-1) +
      (1 / 3) * u 1 0 := by
  norm_num
