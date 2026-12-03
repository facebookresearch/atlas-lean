/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SZumkellerIsSquareOfIsSZumkellerOdd
import MathlibExt.NumberTheory.SZumkellerOddThreeDivisorLowerBound
import Mathlib.Data.Nat.Prime.Defs

/-!
# Tests for the lower bound on odd s-Zumkeller numbers divisible by three
-/

namespace MathlibExtTest.NumberTheory.SZumkellerOddThreeDivisorLowerBound

open MetaMathlibExt

-- Independently enumerate the eight odd primes used in the bound.
example : ((Finset.range 24).filter fun p => p.Prime ∧ p ≠ 2) =
    ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by decide

-- Independently check the numerical value of the squared prime product.
example : (3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 : ℕ) ^ 2 = 12442607161209225 := by decide

-- The next smaller odd multiple of three lies strictly between consecutive squares.
example : ¬ IsSZumkeller 12442607161209219 := by
  intro h
  obtain ⟨m, hm⟩ := (isSquare_of_isSZumkeller_odd _ h (by decide)).exists_sq
  have hlo : (111546434 : ℕ) ^ 2 < m ^ 2 := by rw [← hm]; decide
  have hhi : m ^ 2 < (111546435 : ℕ) ^ 2 := by rw [← hm]; decide
  by_cases hle : m ≤ 111546434
  · exact (not_lt_of_ge (Nat.pow_le_pow_left hle 2)) hlo
  · have hge : 111546435 ≤ m := Nat.lt_of_not_ge hle
    exact (not_lt_of_ge (Nat.pow_le_pow_left hge 2)) hhi

-- The new lower bound also excludes that odd multiple of three.
example : ¬ IsSZumkeller 12442607161209219 := by
  intro h
  exact (by decide : ¬ 12442607161209225 ≤ 12442607161209219)
    (le_of_isSZumkeller_odd_three_dvd _ h (by decide) (by decide))

end MathlibExtTest.NumberTheory.SZumkellerOddThreeDivisorLowerBound
