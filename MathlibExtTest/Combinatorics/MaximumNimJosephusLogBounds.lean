/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.MaximumNimJosephusLogBounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the logarithmic bounds on the Josephus iteration count -/

namespace MathlibExtTest.MaximumNimJosephusLogBounds

open MetaMathlibExt

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

-- At the smallest admissible inputs, the upper bound forces the first shifted step.
example : ∃ p : ℕ, p = 1 ∧ josephus 2 2 = 2 * 2 - Nat.iterate (maximumNimH 2) p 1 := by
  obtain ⟨p, hp, _, hceil, hj⟩ :=
    josephus_eq_mul_sub_iterate_maximumNimH_between_log_bounds 2 2 (by decide) (by decide)
  have hv : Real.log 2 / (Real.log 2 - Real.log (2 - 1)) = 1 := by
    rw [show (2 - 1 : ℝ) = 1 by norm_num, Real.log_one, sub_zero, div_self log_two_pos.ne']
  change p ≤ Nat.ceil (Real.log 2 / (Real.log 2 - Real.log (2 - 1))) at hceil
  rw [hv, Nat.ceil_one] at hceil
  exact ⟨p, Nat.le_antisymm hceil hp, hj⟩

-- At n = 7 the lower bound is attained: the second iterate is exactly the threshold.
example : ∃ p : ℕ, p = 2 ∧ Nat.iterate (maximumNimH 2) p 1 = 7 ∧
    josephus 2 7 = 7 * 2 - Nat.iterate (maximumNimH 2) p 1 := by
  have hw : (Real.log (7 + 1) - Real.log 2) / (Real.log 2 - Real.log (2 - 1)) = 2 := by
    rw [show (7 + 1 : ℝ) = 2 ^ 3 by norm_num, show (2 - 1 : ℝ) = 1 by norm_num,
      Real.log_pow, Real.log_one, sub_zero, div_eq_iff log_two_pos.ne']
    push_cast
    ring
  have hv : Nat.ceil (Real.log 7 / (Real.log 2 - Real.log (2 - 1))) ≤ 3 := by
    rw [show (2 - 1 : ℝ) = 1 by norm_num, Real.log_one, sub_zero, Nat.ceil_le,
      div_le_iff₀ log_two_pos, ← Real.log_pow]
    exact Real.log_le_log (by norm_num) (by norm_num)
  obtain ⟨p, _, hfloor, hceil, hj⟩ :=
    josephus_eq_mul_sub_iterate_maximumNimH_between_log_bounds 2 7 (by decide) (by decide)
  change Nat.floor ((Real.log (7 + 1) - Real.log 2) / (Real.log 2 - Real.log (2 - 1))) ≤ p
    at hfloor
  change p ≤ Nat.ceil (Real.log 7 / (Real.log 2 - Real.log (2 - 1))) at hceil
  rw [hw] at hfloor
  have hlo : 2 ≤ p := (Nat.floor_natCast (R := ℝ) 2).ge.trans hfloor
  have hhi : p ≤ 3 := hceil.trans hv
  interval_cases p
  · exact ⟨2, rfl, by decide, hj⟩
  · exact False.elim ((by decide : josephus 2 7 ≠ 7 * 2 - Nat.iterate (maximumNimH 2) 3 1) hj)

end MathlibExtTest.MaximumNimJosephusLogBounds
