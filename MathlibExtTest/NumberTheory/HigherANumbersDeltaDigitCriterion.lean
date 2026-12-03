/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HigherANumbersDeltaDigitCriterion

/-!
# Tests for the digit criterion for the rounding indicator

Check the digits by exact computation and the base-5 indicator values by the direct
lexicographic calculation in `higherANumberDelta_five_four`, independently of the criterion.
Then exercise the criterion as a client in base 5 and base 2.
-/

namespace MathlibExtTest.NumberTheory.HigherANumbersDeltaDigitCriterion

open MetaMathlibExt

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

-- In base 5, τ = 3/2 has units digit 1 and first fractional digit 2.
example : basePDigit 5 (towerTau 5 4 * 1) 0 = 1 ∧
    basePDigit 5 (towerTau 5 4 * 1) (-1) = 2 ∧ higherANumberDelta 5 4 1 = 1 :=
  ⟨by decide +kernel, by decide +kernel, higherANumberDelta_five_four.1⟩

-- For 2τ = 3 the order is reversed: the units digit is 3 and the fractional digit is 0.
example : basePDigit 5 (towerTau 5 4 * 2) 0 = 3 ∧
    basePDigit 5 (towerTau 5 4 * 2) (-1) = 0 ∧ higherANumberDelta 5 4 2 = 0 :=
  ⟨by decide +kernel, by decide +kernel, higherANumberDelta_five_four.2⟩

example : higherANumberDelta 5 4 1 = 1 :=
  (higherANumberDelta_eq_one_iff 5 4 (by decide) (i := 1) (by decide)).mp (by decide +kernel)

-- The binary case τ = 3 also has a larger units digit than fractional digit.
example : ¬ basePDigit 2 (towerTau 2 1 * 1) 0 < basePDigit 2 (towerTau 2 1 * 1) (-1) := by
  decide +kernel

example : higherANumberDelta 2 1 1 ≠ 1 :=
  mt (higherANumberDelta_eq_one_iff 2 1 (by decide) (i := 1) (by decide)).mpr (by decide +kernel)

-- For τ = 3/2, the nonintegral long reflection sends 1 to 9 and reverses the digit order.
example : higherANumberDelta 5 4 9 = 0 := by
  have h := (higherANumberDelta_reflection 5 4 (by decide)).1 1 (by decide +kernel)
    (by decide) (by decide +kernel)
  rw [show tauDen 5 4 * 5 - 1 = 9 by decide +kernel, higherANumberDelta_five_four.1] at h
  omega

-- The long reflection of 2 is 8. Both scaled values are integral.
example : higherANumberDelta 5 4 2 = 0 ∧ higherANumberDelta 5 4 8 = 0 := by
  have h := (higherANumberDelta_reflection 5 4 (by decide)).2.1 2 (by decide +kernel)
    (by decide) (by decide +kernel)
  rwa [show tauDen 5 4 * 5 - 2 = 8 by decide +kernel] at h

-- The short reflection instead sends 1 to 3, with units digits 1 and 4.
example : higherANumberDelta 5 4 3 = 0 := by
  have h := (higherANumberDelta_reflection 5 4 (by decide)).2.2.1 1 (by decide)
    (by decide) (by decide +kernel)
  change higherANumberDelta 5 4 1 + higherANumberDelta 5 4 3 = 1 at h
  rw [higherANumberDelta_five_four.1] at h
  omega

example : higherANumberDelta 5 4 2 = 0 :=
  (higherANumberDelta_reflection 5 4 (by decide)).2.2.2 2 (by decide) (by decide)
    (by decide +kernel)

-- At p = 2 and d = 1 there are no nonintegral indices; the long reflection fixes 1.
example : higherANumberDelta 2 1 1 = 0 :=
  ((higherANumberDelta_reflection 2 1 (by decide)).2.1 1 (by decide +kernel)
    (by decide) (by decide +kernel)).1

end MathlibExtTest.NumberTheory.HigherANumbersDeltaDigitCriterion
