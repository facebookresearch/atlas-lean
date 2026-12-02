/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.CircuitArrayXRowOne
import MathlibExt.NumberTheory.Recurrences.CircuitArrayXRowOneReduction
import MathlibExt.NumberTheory.Recurrences.CircuitArrayM
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for row one of the one-variable circuit array
-/

open MetaMathlibExt

local notation "x" => (RatFunc.X : RatFunc ℚ)

-- Table 2 specializes at X = 9 to the numerical circuit array (Table 1).
-- Check the first valid column without invoking the row-one closed form.
example : circuitArray 1 2 = (3 * 9 ^ ((2 : ℤ) - 2) * 9 - 1) / (3 * 9 ^ ((2 : ℤ) - 2) * 9 - 3) := by
  norm_num
  exact circuitArray_small.2.2.1

-- Compute the first valid symbolic entry from the grid after its first reduction.
example : circuitArrayX 1 2 = (3 * x - 1) / (3 * x - 3) := by
  let bdry (m : ℕ) := if m = 1 then some ((x - 3) / x) else none
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  have hstart : (bdry 1).getD (2 / 3) = 1 - 3 / x := by
    simp only [bdry, ite_true, Option.getD_some]
    field_simp
  have hL : circuitGrid bdry 1 3 1 .left = 1 - 3 / x := by
    simpa using circuitGrid_front bdry (3 / x) hstart circuitArrayX_front_nonsingular 0 3 (by decide)
  obtain ⟨_, hR, hB⟩ := circuitGrid_eq_one bdry 1
  rw [circuitArrayX_row_one_reduce 0]
  rw [circuitGrid_eq_one_fun bdry 1 3 2 (by decide) (by decide),
    circuitGrid_eq_one_fun bdry 1 4 2 (by decide) (by decide),
    hR 3 1 le_rfl (by decide), hB 3 1 le_rfl (by decide), hL]
  have hfront : 3 / x ≠ 3 := by simpa using circuitArrayX_front_nonsingular 0
  have hd : 1 - 3 / x + 3 * 1 - 1 ≠ 0 := by
    rw [show 1 - 3 / x + 3 * 1 - 1 = 3 - 3 / x by ring]
    exact sub_ne_zero.mpr hfront.symm
  have hden : 3 * x - 3 ≠ 0 := by
    intro h
    exact hfront ((div_eq_iff hx).mpr (sub_eq_zero.mp h).symm)
  calc
    _ = (9 * 1 - 1 + (1 - 3 / x)) / (3 * ((1 - 3 / x) + 3 * 1 - 1)) := by
      simpa only [sub_sub_cancel, div_one] using
        circuitArrayM_row_one.rightEdge_value (1 - 3 / x) 1 one_ne_zero hd
    _ = _ := by
      rw [div_eq_div_iff (mul_ne_zero (by norm_num) hd) hden]
      field_simp
      ring

-- The next column has coefficient 27, as in Table 2.
example : circuitArrayX 1 3 = (27 * x - 1) / (27 * x - 3) := by
  rw [circuitArrayX_row_one 3 (by decide)]
  norm_num
