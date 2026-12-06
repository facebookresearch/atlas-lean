/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.Karma.ZeroCurrentFold
import Mathlib.Tactic.NormNum

/-! # Branch and domain checks for the Karma fast voltage field -/

open Domains.Biology.Biophysics.Karma

-- A rational nontrivial pair of branches, including the slopes of the original field.
private theorem interior_pair :
    fastField 1 0 (5 / 6) 1 = 0 ∧ deriv (fastField 1 0 (5 / 6)) 1 = 2 / 3 ∧
    fastField 1 0 (5 / 6) 3 = 0 ∧ deriv (fastField 1 0 (5 / 6)) 3 = -2 := by
  simp only [(hasDerivAt_fastField_voltage ..).deriv, fastField]
  norm_num

-- The gate endpoints are included, but voltage four is not a zero-current root.
private theorem endpoints :
    (∃ L U : ℝ, 0 < L ∧ L < 2 ∧ 2 < U ∧ U < 4 ∧
      ∀ E : ℝ, fastField 4 0 0 E = 0 ↔ E = 0 ∨ E = L ∨ E = U) ∧
    fastField 4 0 1 2 = 0 ∧ fastField 4 0 1 4 ≠ 0 := by
  refine ⟨roots_of_gate_lt_one (by decide) (by norm_num) (by norm_num), ?_, ?_⟩
  · exact (roots_at_gate_one 4 2).2 (Or.inr rfl)
  · norm_num [fastField]

-- The fold derivatives are not just zeros of a prescribed branch formula.
private theorem fourth_power_fold :
    deriv (deriv (fastField 4 0 1)) 2 = -1 ∧ deriv (fun n => fastField 4 0 n 2) 1 = -16 := by
  obtain ⟨_, _, hEE, hn, _⟩ := fold_at_two_one (M := 4) (by decide)
  exact ⟨hEE, by norm_num at hn; exact hn⟩

-- At E = I = 4 the usual critical-graph denominator vanishes. The actual polynomial
-- can have strictly positive voltage derivative there, or a zero derivative instead.
private theorem voltage_four :
    fastField 1 4 2 4 = 0 ∧ deriv (fastField 1 4 2) 4 = 3 ∧
    fastField 1 4 (13 / 8) 4 = 0 ∧ deriv (fastField 1 4 (13 / 8)) 4 = 0 := by
  simp only [(hasDerivAt_fastField_voltage ..).deriv, fastField]
  norm_num

-- Removing the upper voltage bound from the supercritical classification is false.
private theorem outside_strip : (1 : ℝ) < 5 / 3 ∧ fastField 1 0 (5 / 3) 6 = 0 := by
  norm_num [fastField]

-- Removing positivity of the exponent leaves the same double root above gate one.
private theorem exponent_zero : fastField 0 0 2 2 = 0 := by norm_num [fastField]
