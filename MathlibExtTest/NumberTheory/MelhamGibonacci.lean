/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Int.Fib.Basic
import Mathlib.Tactic.NormNum.NatFib
import MathlibExt.NumberTheory.MelhamGibonacci

/-! # Tests for the four-sequence Melham-type identity -/

namespace MetaMathlibExt

private noncomputable def seeded (u v : ℝ) (j : ℤ) : ℝ :=
  u * Int.fib (j - 1) + v * Int.fib j

private theorem seeded_recurrence (u v : ℝ) (j : ℤ) :
    seeded u v (j + 2) = seeded u v (j + 1) + seeded u v j := by
  have h := Int.fib_add_two (j - 1)
  rw [show j - 1 + 2 = j + 2 - 1 by omega, show j - 1 + 1 = j + 1 - 1 by omega] at h
  simp only [seeded, h, Int.fib_add_two j, Int.cast_add, mul_add]
  ac_rfl

private noncomputable def lhs (n : ℕ) : ℝ :=
  let S (A B : ℤ → ℝ) (a b : ℤ) := ∑ j ∈ Finset.range (2 * n), A (a + j) * B (b + j)
  let G := seeded 1 2
  let H := seeded 2 (-1)
  let I := seeded (-1) 3
  let J := seeded 3 1
  2 * S G J (-1) (-2) * S H I 0 1 + 2 * S I J 1 (-2) * S G H (-1) 0 +
    2 * S G I (-1) 1 * S H J 0 (-2)

private noncomputable def rhs (n : ℕ) : ℝ :=
  let P (j : ℤ) := seeded 1 2 (-1 + j) * seeded 2 (-1) (0 + j) *
    seeded (-1) 3 (1 + j) * seeded 3 1 (-2 + j)
  (Nat.fib (2 * n) : ℝ) ^ 2 * (P (n - 2) + 4 * P (n - 1) + 4 * P n + P (n + 1))

-- The empty window, and two nonempty windows with mixed signs and distinct seeds and shifts.
example : lhs 0 = 0 ∧ rhs 0 = 0 := by
  constructor <;> norm_num [lhs, rhs]

example : lhs 1 = 166 ∧ rhs 1 = 166 := by
  constructor <;> norm_num [lhs, rhs, seeded, Finset.sum_range_succ, Int.fib, Int.even_iff, Int.odd_iff]

example : lhs 2 = 1494 ∧ rhs 2 = 1494 := by
  constructor <;> norm_num [lhs, rhs, seeded, Finset.sum_range_succ, Int.fib, Int.even_iff, Int.odd_iff]

-- API check: instantiate the result at the same four sequences and shifts.
example : lhs 2 = rhs 2 := by
  simpa only [lhs, rhs, add_sub_assoc, add_assoc, mul_assoc] using
    four_gibonacci_melham_type_identity (seeded 1 2) (seeded 2 (-1)) (seeded (-1) 3) (seeded 3 1)
      (seeded_recurrence 1 2) (seeded_recurrence 2 (-1)) (seeded_recurrence (-1) 3)
      (seeded_recurrence 3 1) 2 (-1) 0 1 (-2)

end MetaMathlibExt
