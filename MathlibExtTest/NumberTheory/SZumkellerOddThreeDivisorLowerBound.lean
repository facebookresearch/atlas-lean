/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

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

-- The next smaller odd multiple of three cannot be s-Zumkeller.
example : ¬ IsSZumkeller 12442607161209219 := by
  intro h
  exact (by decide : ¬ 12442607161209225 ≤ 12442607161209219)
    (le_of_isSZumkeller_odd_three_dvd _ h (by decide) (by decide))

end MathlibExtTest.NumberTheory.SZumkellerOddThreeDivisorLowerBound
