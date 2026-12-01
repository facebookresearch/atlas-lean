/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import OpenConjectures.NumberTheory.InfinitelyManyPerfectNumbers.Statement
import Mathlib.Order.Interval.Finset.Basic

/-! External source interfaces and concrete boundary checks. -/

namespace OpenConjecturesTest.InfinitelyManyPerfectNumbers

open OpenConjectures.NumberTheory.InfinitelyManyPerfectNumbers

example : ¬ Nat.Perfect 0 := by decide
example : ¬ Nat.Perfect 1 := by decide
example : Nat.Perfect 6 := by decide
example : Nat.Perfect 28 := by decide
example : ¬ Nat.Perfect 12 := by decide

/-- Positive integer 6 equals the sum of its proper divisors 1,2,3. -/
example : Nat.properDivisors 6 = {1, 2, 3} := by decide

/-- Every perfect number in the imported definition is positive. -/
theorem positive (n : ℕ) (h : Nat.Perfect n) : 0 < n := h.2

/-- Infinitude means there is a positive perfect number beyond every natural bound. -/
theorem source_unbounded : conjecture ↔ ∀ b : ℕ, ∃ n : ℕ, Nat.Perfect n ∧ b < n := by
  exact Set.infinite_iff_exists_gt

end OpenConjecturesTest.InfinitelyManyPerfectNumbers
