/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SchreierAvoidingMultiplesCount

open Finset MetaMathlibExt

-- These counts come from enumerating the subsets, independently of the binomial formula.
private theorem small_counts_two :
    schreierAvoidingMultiplesCount 2 1 = 1 ∧ schreierAvoidingMultiplesCount 2 2 = 1 ∧
      schreierAvoidingMultiplesCount 2 3 = 2 ∧ schreierAvoidingMultiplesCount 2 4 = 4 ∧
      schreierAvoidingMultiplesCount 2 5 = 7 := by decide

private theorem small_counts_three :
    schreierAvoidingMultiplesCount 3 1 = 1 ∧ schreierAvoidingMultiplesCount 3 2 = 1 ∧
      schreierAvoidingMultiplesCount 3 3 = 2 ∧ schreierAvoidingMultiplesCount 3 4 = 3 ∧
      schreierAvoidingMultiplesCount 3 5 = 5 ∧ schreierAvoidingMultiplesCount 3 6 = 9 := by
  decide

-- The proved statement is exactly the one that was deferred in `WantedExt`.
example : ∀ {u : ℕ}, 2 ≤ u →
    (∀ n, 1 ≤ n → n ≤ 2 * u - 1 → schreierAvoidingMultiplesCount u n = Nat.fib n) ∧
    ∀ n, 2 * u ≤ n →
      (schreierAvoidingMultiplesCount u n : ℤ) =
        ∑ i ∈ Finset.Icc 1 u,
            (-1 : ℤ) ^ (i - 1) * u.choose i * schreierAvoidingMultiplesCount u (n - i) +
          schreierAvoidingMultiplesCount u (n - 2 * u + 1) :=
  fun hu => schreierAvoidingMultiplesCount_fib_and_recurrence hu

-- Both ends of the Fibonacci range `1 ≤ n ≤ 2u - 1`, for `u = 3`.
example : schreierAvoidingMultiplesCount 3 1 = Nat.fib 1 :=
  (schreierAvoidingMultiplesCount_fib_and_recurrence (u := 3) (by decide)).1 1 (by decide)
    (by decide)

example : schreierAvoidingMultiplesCount 3 5 = Nat.fib 5 :=
  (schreierAvoidingMultiplesCount_fib_and_recurrence (u := 3) (by decide)).1 5 (by decide)
    (by decide)

-- The range is tight: the count leaves the Fibonacci numbers at `n = 2u`.
example : schreierAvoidingMultiplesCount 3 6 ≠ Nat.fib 6 := by decide

-- `2 ≤ u` is needed: for `u = 1` the ground set is empty, so the count is not `Nat.fib`.
example : schreierAvoidingMultiplesCount 1 1 = 0 ∧ Nat.fib 1 = 1 := by decide

-- The recurrence at its first index `n = 2u`, where all three signed terms occur.
example : (schreierAvoidingMultiplesCount 3 6 : ℤ) =
    ∑ i ∈ Icc 1 3, (-1 : ℤ) ^ (i - 1) * ((3 : ℕ).choose i : ℤ) *
        schreierAvoidingMultiplesCount 3 (6 - i) +
      schreierAvoidingMultiplesCount 3 (6 - 2 * 3 + 1) :=
  (schreierAvoidingMultiplesCount_fib_and_recurrence (u := 3) (by decide)).2 6 (by decide)

-- The same identity evaluated: `9 = 3 * 5 - 3 * 3 + 1 * 2 + 1`.
example : ((9 : ℕ) : ℤ) = 3 * 5 - 3 * 3 + 1 * 2 + 1 := by decide

example : (schreierAvoidingMultiplesCount 2 5 : ℤ) =
    ∑ i ∈ Icc 1 2, (-1 : ℤ) ^ (i - 1) * ((2 : ℕ).choose i : ℤ) *
        schreierAvoidingMultiplesCount 2 (5 - i) +
      schreierAvoidingMultiplesCount 2 (5 - 2 * 2 + 1) :=
  (schreierAvoidingMultiplesCount_fib_and_recurrence (u := 2) (by decide)).2 5 (by decide)

-- At the first recurrence index for `u = 3`, the parent index is 16, not 18.
example : schreierAvoidingMultiplesCount 3 6 = schreierParentD 3 16 := by
  exact schreierAvoidingMultiplesCount_eq_schreierParentD (u := 3) (n := 6)
    (by decide) (by decide)

-- Independently count the actual subsets and evaluate the parent recurrence past the cutoff.
example : schreierAvoidingMultiplesCount 4 9 = 38 := by decide

example : schreierParentD 4 33 = 38 := by
  rw [schreierParentD_eq_sum_choose (u := 4) (n := 33) (by decide) (by decide)]
  decide
