/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Instrumentation.VanDerPauwSheetResistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open Real WantedExt.Physics

namespace PhyslibExtTest.Instrumentation.VanDerPauwSheetResistance

-- The equal-resistance candidate is positive and solves the scalar equation directly.
private theorem equalRoot :
    0 < π / log 2 ∧
      exp (-π / (π / log 2)) + exp (-π / (π / log 2)) = 1 := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  refine ⟨div_pos pi_pos hlog, ?_⟩
  have he : -(π : ℝ) / (π / log 2) = -log 2 := by
    field_simp [pi_pos.ne', hlog.ne']
  rw [he, exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

-- For (1, 1), the unique positive solution is the explicit candidate and attains both bounds.
example : ∃! r : ℝ, 0 < r ∧ exp (-π / r) + exp (-π / r) = 1 ∧
    r = π * (1 + 1) / (2 * log 2) ∧ r = π * min 1 1 / log 2 := by
  have h := vanDerPauw_sheetResistance (R_A := 1) (R_B := 1) (by norm_num) (by norm_num)
  have hF : exp (-π * 1 / (π / log 2)) + exp (-π * 1 / (π / log 2)) = 1 := by
    simpa only [mul_one] using equalRoot.2
  refine ⟨π / log 2, ⟨equalRoot.1, equalRoot.2,
    (h.2.1 _ equalRoot.1 hF).2.1.mpr rfl, (h.2.2 _ equalRoot.1 hF).2.mpr rfl⟩, ?_⟩
  intro r hr
  have hrF : exp (-π * 1 / r) + exp (-π * 1 / r) = 1 := by
    simpa only [mul_one] using hr.2.1
  simpa only [mul_one] using (h.2.1 r hr.1 hrF).2.2 rfl

-- For (1, 2), both bounds are strict, and the same root is unique for the swapped inputs.
example : ∃ r : ℝ, π / log 2 < r ∧ r < π * (1 + 2) / (2 * log 2) ∧
    exp (-π / r) + exp (-π * 2 / r) = 1 ∧
    ∀ s : ℝ, 0 < s → exp (-π * 2 / s) + exp (-π / s) = 1 → s = r := by
  have h := vanDerPauw_sheetResistance (R_A := 1) (R_B := 2) (by norm_num) (by norm_num)
  obtain ⟨r, ⟨hr, hF⟩, _⟩ := h.1.2.2.2.2
  have hne : (1 : ℝ) ≠ 2 := by norm_num
  obtain ⟨hupper, heqUpper, _⟩ := h.2.1 r hr hF
  obtain ⟨hlower, heqLower⟩ := h.2.2 r hr hF
  have hlo := lt_of_le_of_ne hlower (Ne.symm (fun e => hne (heqLower.mp e)))
  have hhi := lt_of_le_of_ne hupper (fun e => hne (heqUpper.mp e))
  have hrF : exp (-π / r) + exp (-π * 2 / r) = 1 := by
    simpa only [mul_one] using hF
  refine ⟨r, ?_, hhi, hrF, ?_⟩
  · simpa only [min_eq_left (by norm_num : (1 : ℝ) ≤ 2), mul_one] using hlo
  have hswap := vanDerPauw_sheetResistance (R_A := 2) (R_B := 1) (by norm_num) (by norm_num)
  have hmono := hswap.1.2.1
  intro s hs hsF
  apply hmono.injOn (show s ∈ Set.Ioi (0 : ℝ) from hs) (show r ∈ Set.Ioi (0 : ℝ) from hr)
  simpa only [mul_one] using hsF.trans ((add_comm _ _).trans hrF).symm

end PhyslibExtTest.Instrumentation.VanDerPauwSheetResistance
