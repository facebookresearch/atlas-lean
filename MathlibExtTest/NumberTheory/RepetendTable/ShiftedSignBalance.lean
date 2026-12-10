/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.RepetendTable.ShiftedSignBalance

open Finset MetaMathlibExt

private noncomputable def d (z : ℕ) : ℝ :=
  (((z + 4) % 9 : ℕ) : ℝ) + 2 / 3 - (((2 * z + 1) % 9 : ℕ) + (1 / 3 : ℝ))

-- Before shifts the residues tie at 3; the fraction makes this a positive entry.
-- Removing multiples of 3 removes one positive entry (3) and one negative entry (6).
example : ((Icc 1 8).filter fun z => 0 < d z) = {1, 2, 3, 4} ∧
    ((Icc 1 8).filter fun z => d z < 0) = {5, 6, 7, 8} ∧
    ((Icc 1 8).filter fun z => ¬ 3 ∣ z ∧ 0 < d z) = {1, 2, 4} ∧
    ((Icc 1 8).filter fun z => ¬ 3 ∣ z ∧ d z < 0) = {5, 7, 8} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext z <;>
    simp only [mem_filter, mem_Icc, mem_insert, mem_singleton] <;>
    by_cases hz : z ≤ 8
  all_goals first | (interval_cases z <;> norm_num [d]) | omega

-- The public theorem also handles exponent one, where no nonzero index is excluded.
example :
    let d : ℕ → ℝ := fun z =>
      (((2 * z) % 3 : ℕ) : ℝ) + 2 / 3 - ((z % 3 : ℕ) + (1 / 3 : ℝ))
    ((Icc 1 2).filter fun z => ¬ 3 ∣ z ∧ 0 < d z).card =
      ((Icc 1 2).filter fun z => ¬ 3 ∣ z ∧ d z < 0).card := by
  simpa using (sign_balance_shifted_linear_residues 3 1 (by decide) (by decide) 1 2 0 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)).2 (Or.inl rfl)
