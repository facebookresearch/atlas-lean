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

private noncomputable def companionLhs (G : ℤ → ℝ) (n : ℕ) (k : ℤ) : ℝ :=
  6 * (∑ j ∈ Finset.range (2 * n), G (j + k) ^ 2) *
    (∑ j ∈ Finset.range (2 * n), G (j + k) * (G (j + k + 1) + G (j + k - 1)))

private noncomputable def companionRhs (G : ℤ → ℝ) (n : ℕ) (k : ℤ) : ℝ :=
  (Nat.fib (2 * n) : ℝ) ^ 2 *
    (G (k + n - 2) ^ 3 * (G (k + n - 1) + G (k + n - 3)) +
      4 * G (k + n - 1) ^ 3 * (G (k + n) + G (k + n - 2)) +
      4 * G (k + n) ^ 3 * (G (k + n + 1) + G (k + n - 1)) +
      G (k + n + 1) ^ 3 * (G (k + n + 2) + G (k + n)))

example (G : ℤ → ℝ) : companionLhs G 0 (-2) = 0 ∧ companionRhs G 0 (-2) = 0 := by
  constructor <;> norm_num [companionLhs, companionRhs]

-- At k = 2 and n = 1 the two window sums are 5 and 11.
-- Compute both sides, including the weighted sum on the right, independently.
example : companionLhs (seeded 0 1) 1 2 = 330 ∧ companionRhs (seeded 0 1) 1 2 = 330 := by
  have h3 : Int.fib 3 = 2 := by
    calc
      Int.fib 3 = Int.fib 1 + Int.fib 2 := Int.fib_add_two 1
      _ = 2 := by norm_num [Int.fib_one, Int.fib_two]
  have h4 : Int.fib 4 = 3 := by
    calc
      Int.fib 4 = Int.fib 2 + Int.fib 3 := Int.fib_add_two 2
      _ = 3 := by norm_num [Int.fib_two, h3]
  have h5 : Int.fib 5 = 5 := by
    calc
      Int.fib 5 = Int.fib 3 + Int.fib 4 := Int.fib_add_two 3
      _ = 5 := by norm_num [h3, h4]
  constructor <;>
    norm_num [companionLhs, companionRhs, seeded, Finset.sum_range_succ,
      Int.fib_zero, Int.fib_one, Int.fib_two, h3, h4, h5]

-- Apply the public theorem at a negative offset with non-Fibonacci seeds.
example : companionLhs (seeded 1 2) 2 (-1) = companionRhs (seeded 1 2) 2 (-1) :=
  gibonacci_sum_sq_mul_sum_lucas_like (seeded 1 2) (seeded_recurrence 1 2) 2 (-1)

-- For G = H = F, the shifts k = 0 and r = 2 give window sums 1 and 2 at n = 1.
private noncomputable def mixedLhs (n : ℕ) : ℝ :=
  6 * (∑ j ∈ Finset.range (2 * n), seeded 0 1 j ^ 2) *
    (∑ j ∈ Finset.range (2 * n), seeded 0 1 (2 + j) * seeded 0 1 j)

private noncomputable def mixedRhs (n : ℕ) : ℝ :=
  (Nat.fib (2 * n) : ℝ) ^ 2 *
    (seeded 0 1 (2 + n - 2) * seeded 0 1 (n - 2) ^ 3 +
      4 * seeded 0 1 (2 + n - 1) * seeded 0 1 (n - 1) ^ 3 +
      4 * seeded 0 1 (2 + n) * seeded 0 1 n ^ 3 +
      seeded 0 1 (2 + n + 1) * seeded 0 1 (n + 1) ^ 3)

example : mixedLhs 0 = 0 ∧ mixedRhs 0 = 0 := by
  constructor <;> norm_num [mixedLhs, mixedRhs]

example : mixedLhs 1 = 12 ∧ mixedRhs 1 = 12 := by
  constructor <;>
    norm_num [mixedLhs, mixedRhs, seeded, Finset.sum_range_succ, Int.fib, Int.even_iff, Int.odd_iff]

example : mixedLhs 1 = mixedRhs 1 := by
  simpa only [mixedLhs, mixedRhs, zero_add] using
    six_mul_sum_gibonacci_sq_mul_sum_mixed (seeded 0 1) (seeded 0 1)
      (seeded_recurrence 0 1) (seeded_recurrence 0 1) 1 0 2

end MetaMathlibExt
