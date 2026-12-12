/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AgeStructuredMalaria
import Mathlib.Tactic.NormNum

/-! # Computation checks for the age-structured malaria model -/

open Domains.Biology.Epidemiology.AgeStructuredMalaria

private def rates : Rates where
  Λh := 3
  Λv := 6
  μv := 2
  βv := fun _ => 1
  βh := fun _ => 1
  μh := fun _ => 4
  δ := fun _ => 2
  r₁ := fun _ => 1
  r₂ := fun _ => 1

-- The boundary density matches the constant susceptible inflow.
example : rates.parasiteFreeHuman 0 = 3 := by
  rw [Rates.parasiteFreeHuman_eq]
  norm_num [rates]

-- This fixture distinguishes integrated mortality over the age interval from mortality at its end.
example : rates.parasiteFreeHuman 2 = 3 * Real.exp (-8) := by
  rw [Rates.parasiteFreeHuman_eq]
  norm_num [rates, intervalIntegral.integral_const, smul_eq_mul]

-- With no infectious humans, recruitment enters only the first mosquito coordinate.
example : rates.vectorReaction (0, ![2, 3]) = ![2, -6] := by
  rw [Rates.vectorReaction_eq,
    Rates.vectorForce_eq_zero_of_infectious_eq_zero _ _ (by rfl)]
  norm_num [rates]

-- The critical value belongs to the closed threshold, not the strict one.
example (p : Rates) (h : p.cycleGain = 1) : p.R0 ≤ 1 ∧ ¬p.R0 < 1 := by
  rw [Rates.R0_le_one_iff, Rates.R0_lt_one_iff, h]
  norm_num
