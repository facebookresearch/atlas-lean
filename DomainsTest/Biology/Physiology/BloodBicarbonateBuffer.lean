/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.BloodBicarbonateBuffer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Bicarbonate buffer of blood examples -/

open Domains.Biology.Physiology.BloodBicarbonateBuffer

-- Non-vacuity: for any positive bicarbonate concentration, carbon dioxide pressure and `Ka` with
-- pKa 6.1, the equilibrium hydrogen-ion concentration `Ka * (0.03 * P_CO₂) / [HCO₃⁻]` satisfies the
-- hypotheses, and its pH is given by the buffer equation.
example (HCO3 PCO2 Ka : ℝ) (hHCO3 : 0 < HCO3) (hPCO2 : 0 < PCO2) (hKa : 0 < Ka)
    (hpKa : (6.1 : ℝ) = -Real.logb 10 Ka) :
    -Real.logb 10 (Ka * (0.03 * PCO2) / HCO3) =
      6.1 + Real.logb 10 (HCO3 / (0.03 * PCO2)) := by
  have hne : HCO3 ≠ 0 := hHCO3.ne'
  refine blood_bicarbonate_buffer hHCO3 hPCO2 ?_ hKa rfl hpKa ?_
  · exact div_pos (mul_pos hKa (by linarith)) hHCO3
  · field_simp

-- The normal ratio: `[HCO₃⁻] = 24` mmol/L and `P_CO₂ = 40` mmHg give the 20 to 1 ratio of
-- bicarbonate to dissolved carbon dioxide, so the pH is `6.1 + log₁₀ 20`.
example (pH h Ka : ℝ) (hh : 0 < h) (hKa : 0 < Ka) (hpH : pH = -Real.logb 10 h)
    (hpKa : (6.1 : ℝ) = -Real.logb 10 Ka) (heq : h * 24 = Ka * (0.03 * 40)) :
    pH = 6.1 + Real.logb 10 20 := by
  have := blood_bicarbonate_buffer (by norm_num) (by norm_num) hh hKa hpH hpKa heq
  rw [this]
  norm_num
