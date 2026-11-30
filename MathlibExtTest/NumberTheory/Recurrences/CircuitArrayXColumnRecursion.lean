/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.CircuitArrayXColumnRecursion
import MathlibExt.NumberTheory.Recurrences.CircuitArrayXSmallEntries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MetaMathlibExt

local notation "x" => (RatFunc.X : RatFunc ℚ)

private def pairedTriangle (l r : RatFunc ℚ) : CircuitEdge → RatFunc ℚ
  | .left => l
  | .right | .base => r

private theorem linear_ne_zero (n : ℕ) : (n : RatFunc ℚ) * x - 1 ≠ 0 := by
  have hp : (n : Polynomial ℚ) * Polynomial.X - 1 ≠ 0 := by
    intro h
    simpa using congrArg (Polynomial.eval 0) h
  simpa only [map_sub, map_mul, map_natCast, map_one, RatFunc.algebraMap_X] using
    RatFunc.algebraMap_ne_zero hp

-- The initial value, calculated independently of the column recursion.
example : circuitArrayX 0 1 = (x - 3) / x := circuitArrayX_zero_one

-- The diagonal left edge in column 2: both input triangles have edges ((X - 3)/X, 1, 1).
example : circuitArrayX 2 2 = circuitPerimeter (pairedTriangle (circuitArrayX 0 1) 1)
    (pairedTriangle (circuitArrayX 0 1) 1) := by
  rw [circuitArrayX_small_entries.1, circuitArrayX_zero_one,
    (circuitReduction_of_right_eq_base _ (pairedTriangle 1 1) rfl rfl).1]
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  have h₁ : x - 1 ≠ 0 := by simpa using linear_ne_zero 1
  have hd : 3 * x - 3 ≠ 0 := by
    rw [show 3 * x - 3 = 3 * (x - 1) by ring]
    exact mul_ne_zero (by norm_num) h₁
  simp only [pairedTriangle, mul_one]
  rw [show (x - 3) / x + 1 + 1 = (3 * x - 3) / x by field_simp; ring]
  field_simp

-- The right edge in column 2: the last two input triangles come from negative rows.
example : circuitArrayX 1 2 = circuitRightEdge (pairedTriangle (circuitArrayX 0 1) 1)
    (pairedTriangle 1 1) (pairedTriangle 1 1) := by
  rw [circuitArrayX_small_entries.2.2, circuitArrayX_zero_one,
    (circuitReduction_of_right_eq_base _ _ rfl rfl).2.2]
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  have h₁ : x - 1 ≠ 0 := by simpa using linear_ne_zero 1
  have hd : 3 * x - 3 ≠ 0 := by
    rw [show 3 * x - 3 = 3 * (x - 1) by ring]
    exact mul_ne_zero (by norm_num) h₁
  simp only [pairedTriangle, mul_one]
  rw [show (x - 3) / x + 1 + 1 = (3 * x - 3) / x by field_simp; ring]
  norm_num
  field_simp
  ring

-- The interior left edge in column 3: both preceding-column triangles have nontrivial left edges.
example : circuitArrayX 2 3 = circuitLeftEdge
    (pairedTriangle (circuitArrayX 2 2) (circuitArrayX 1 2)) (pairedTriangle (circuitArrayX 0 2) 1)
    (pairedTriangle (circuitArrayX 0 2) 1) := by
  have hf : circuitArrayX 0 2 = (3 * x - 1) / (3 * x) := by
    rw [(circuitArrayX_row_zero 2 (by norm_num)).1]
    norm_num
  rw [circuitArrayX_small_entries.2.1,
    (circuitReduction_of_right_eq_base _ _ rfl rfl).2.1,
    circuitArrayX_small_entries.1, circuitArrayX_small_entries.2.2, hf]
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  have h₁ : x - 1 ≠ 0 := by simpa using linear_ne_zero 1
  have h₃ : 3 * x - 1 ≠ 0 := by simpa using linear_ne_zero 3
  have h₉ : 9 * x - 1 ≠ 0 := by simpa using linear_ne_zero 9
  have hd : 3 * x - 3 ≠ 0 := by
    rw [show 3 * x - 3 = 3 * (x - 1) by ring]
    exact mul_ne_zero (by norm_num) h₁
  simp only [pairedTriangle, mul_one]
  rw [show 2 * (x - 3) / (3 * x - 3) + (3 * x - 1) / (3 * x - 3) +
      (3 * x - 1) / (3 * x - 3) = 8 / 3 by field_simp; ring,
    show (3 * x - 1) / (3 * x) + 1 + 1 = (9 * x - 1) / (3 * x) by field_simp; ring]
  symm
  field_simp
  ring

-- Client of the general theorem, including the negative-row convention at the first right edge.
example : circuitArrayX 1 2 = circuitRightEdge (pairedTriangle (circuitArrayX 0 1) 1)
    (pairedTriangle 1 1) (pairedTriangle 1 1) := by
  have h := circuitArrayX_inductive.2.2.1 2 2 (by norm_num) le_rfl
  norm_num at h
  convert h using 2 <;> funext e <;> cases e <;> rfl

end MetaMathlibExt
