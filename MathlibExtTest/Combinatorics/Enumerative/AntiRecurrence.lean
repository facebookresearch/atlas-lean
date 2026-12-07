/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AntiRecurrence

/-!
# Tests for automatic corrections of bounded anti-recurrence sequences

Apply the bounded-form theorem to the anti-Fibonacci, anti-Pell, anti-Jacobsthal, and
anti-Tribonacci forms. These include strict boundedness and equality at the bound,
bases two and three, and coefficient lists of lengths two and three.

Source: Robbert Fokkink and Gandhar Joshi, *Anti-Recurrence Sequences*, INTEGERS 26 (2026),
Article A24, Theorem 4.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.AntiRecurrence

open MetaMathlibExt

example : IsKAutomatic 2 fun n => (antiRecurrence [1, 1] (n + 1) : ℤ) - 5 * (n + 1) := by
  simpa using antiRecurrence_sub_isKAutomatic_of_bounded [1, 1]
    (by simp) (by decide) (by decide)

example : IsKAutomatic 3 fun n => (antiRecurrence [1, 2] (n + 1) : ℤ) - 7 * (n + 1) := by
  simpa using antiRecurrence_sub_isKAutomatic_of_bounded [1, 2]
    (by simp) (by decide) (by decide)

example : IsKAutomatic 3 fun n => (antiRecurrence [2, 1] (n + 1) : ℤ) - 7 * (n + 1) := by
  simpa using antiRecurrence_sub_isKAutomatic_of_bounded [2, 1]
    (by simp) (by decide) (by decide)

example : IsKAutomatic 3 fun n => (antiRecurrence [1, 1, 1] (n + 1) : ℤ) - 10 * (n + 1) := by
  simpa using antiRecurrence_sub_isKAutomatic_of_bounded [1, 1, 1]
    (by simp) (by decide) (by decide)

end MathlibExtTest.Combinatorics.Enumerative.AntiRecurrence
