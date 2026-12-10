/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.GridInterpolatedCovariance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the identifiability of grid-interpolated random-effect covariance

The source's example: with three grid points and one subject measured exactly at them, the
design matrix has `6` rows but `7` columns, so its rank is below `7` and the model is not
identifiable.
-/

@[expose] public section

set_option autoImplicit false

open WantedExt.Biology.GridInterpolatedCovarianceWanted

namespace DomainsTest.Biology.StatisticalGenetics.GridInterpolatedCovariance

/-- The grid `0, 1, 2`. -/
noncomputable def grid3 : Fin 3 → ℝ := ![0, 1, 2]

/-- One subject, measured at the three grid points. -/
noncomputable def times3 : ∀ _ : Fin 1, Fin 3 → ℝ := fun _ a => grid3 a

/-- The left end of each measurement's grid interval: `[0, 1]`, `[1, 2]` and `[1, 2]`. -/
def left3 : ∀ _ : Fin 1, Fin 3 → Fin 3 := fun _ a => if a = 2 then 1 else a

/-- The right end of each measurement's grid interval. -/
def right3 : ∀ _ : Fin 1, Fin 3 → Fin 3 := fun _ a => if a = 2 then 2 else a + 1

theorem grid3_strictMono : StrictMono grid3 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [grid3]

theorem adjacent3 : ∀ i a, (right3 i a).val = (left3 i a).val + 1 := by
  decide

theorem times3_mem : ∀ i a, grid3 (left3 i a) ≤ times3 i a ∧ times3 i a ≤ grid3 (right3 i a) := by
  intro i a
  fin_cases a <;> norm_num [grid3, times3, left3, right3]

/-- Measured only at the grid points, the model is not identifiable. -/
example : ¬ Identifiable (fun i a => interpolationRow grid3 (times3 i a) (left3 i a)
    (right3 i a)) := by
  obtain ⟨-, hrows, -, -, hid⟩ := covariance_identifiable_iff_rank_eq 1 3 (fun _ => 3) grid3
    times3 left3 right3 grid3_strictMono adjacent3 times3_mem
  intro h
  have hrank := hid.1 h
  have hle := Matrix.rank_le_card_height (designMatrix fun i a =>
    interpolationRow grid3 (times3 i a) (left3 i a) (right3 i a))
  rw [hrows] at hle
  simp at hle hrank
  omega

end DomainsTest.Biology.StatisticalGenetics.GridInterpolatedCovariance
