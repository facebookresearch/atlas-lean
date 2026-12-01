/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.UnderdampedStepResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace ControlTheory.UnderdampedStep

private theorem threeFourFrequency : frequency 5 (3 / 5) = 4 := by
  unfold frequency
  rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
  norm_num

example : IsSolution 5 (3 / 5) (response 3 4) (velocity 3 4) := by
  have h := response_isSolution (ω := 5) (ζ := 3 / 5) (by norm_num) (by norm_num) (by norm_num)
  rw [threeFourFrequency, show (3 / 5 : ℝ) * 5 = 3 by norm_num] at h
  exact h

-- A nonstationary point sees the sine term in both the displacement and velocity formulas.
example : response 3 4 (Real.pi / 8) = 1 - Real.exp (-3 * (Real.pi / 8)) * (3 / 4) := by
  have h : (4 : ℝ) * (Real.pi / 8) = Real.pi / 2 := by linarith
  simp [response, h]

example : deriv (response 3 4) (Real.pi / 8) = (25 / 4) * Real.exp (-3 * (Real.pi / 8)) := by
  rw [(hasDerivAt_response 3 (b := 4) (by norm_num) _).deriv]
  have h : (4 : ℝ) * (Real.pi / 8) = Real.pi / 2 := by linarith
  norm_num [velocity, h]

example : deriv (velocity 3 4) 0 = 25 := by
  rw [(hasDerivAt_velocity 3 (b := 4) (by norm_num) 0).deriv]
  norm_num

example : response 3 4 (Real.pi / 4) = 1 + Real.exp (-3 * (Real.pi / 4)) :=
  response_at_pi_div 3 (b := 4) (by norm_num)

example : IsLeast {t : ℝ | 0 < t ∧ velocity 3 4 t = 0} (Real.pi / 4) :=
  isLeast_positive_velocity_zero 3 (b := 4) (by norm_num)

example (t : ℝ) : response 3 4 t =
    1 - (Real.exp (-3 * t) / (4 / 5)) * Real.sin (4 * t + Real.arccos (3 / 5)) := by
  have h := response_eq_phase (ω := 5) (ζ := 3 / 5) (by norm_num) (by norm_num) (by norm_num) t
  rw [threeFourFrequency, show (3 / 5 : ℝ) * 5 = 3 by norm_num] at h
  rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq_eq_abs] at h
  simpa only [abs_of_nonneg (show (0 : ℝ) ≤ 4 / 5 by norm_num)] using h

end ControlTheory.UnderdampedStep
