/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ThreeTypeRevenue.TwoBidder
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.MechanismDesign.ThreeTypeRevenue

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.ThreeTypeRevenue

example : (∑ t, ∑ s, jointMass t s) = 1 := jointMass_sum

example : IsDominantStrategyIncentiveCompatible expectedUtility physicalRule := physical_dsic

-- The left type's half-item lottery. On failure the first item is left over and a second buyer
-- who values it receives it; on success it goes to the first buyer. The second item is left over
-- on both coins.
example : ((physical .left (true, true) false).1 .first,
    (physical .left (true, true) false).1 .second) = (some .second, some .second) := by
  simp [physical, gets, chosen, accepts, leftover, highBit]

example : ((physical .left (true, true) true).1 .first,
    (physical .left (true, true) true).1 .second) = (some .first, some .second) := by
  simp [physical, gets, chosen, accepts, leftover, highBit]

-- Realized payments `(first buyer, second buyer)`: the lottery charges `1` only on success, and
-- the second buyer pays `1/64` for each leftover item it actually receives.
example : ((physical .left (true, true) false).2 .first,
    (physical .left (true, true) false).2 .second) = (0, 1 / 32) := by
  norm_num [physical, charge, chosen, leftoverPayment, leftoverPrice, accepts, leftover, highBit,
    gets, indicator]

example : ((physical .left (true, true) true).2 .first,
    (physical .left (true, true) true).2 .second) = (1, 1 / 64) := by
  norm_num [physical, charge, chosen, leftoverPayment, leftoverPrice, accepts, leftover, highBit,
    gets, indicator]

-- A second buyer who values neither item receives nothing and pays nothing.
example (coin : Bool) : (physical .left (false, false) coin).1 .first ≠ some .second ∧
    (physical .left (false, false) coin).2 .second = 0 := by
  cases coin <;> norm_num [physical, gets, chosen, accepts, leftover, highBit, leftoverPayment,
    indicator]

-- The right type's singleton is not randomized: on both coins the second item goes to the first
-- buyer at `2`, and only the first item is left over.
example (coin : Bool) : ((physical .right (true, true) coin).1 .first,
    (physical .right (true, true) coin).1 .second) = (some .second, some .first) := by
  cases coin <;> simp [physical, gets, chosen, accepts, leftover, highBit]

example (coin : Bool) : ((physical .right (true, true) coin).2 .first,
    (physical .right (true, true) coin).2 .second) = (2, 1 / 64) := by
  cases coin <;> norm_num [physical, charge, chosen, leftoverPayment, leftoverPrice, accepts,
    leftover, highBit, gets, indicator]

-- The high type takes the bundle at `5`; nothing is left for the second buyer.
example (coin : Bool) : ((physical .high (true, true) coin).1 .first,
    (physical .high (true, true) coin).1 .second) = (some .first, some .first) := by
  cases coin <;> simp [physical, gets, chosen]

example (coin : Bool) : ((physical .high (true, true) coin).2 .first,
    (physical .high (true, true) coin).2 .second) = (5, 0) := by
  cases coin <;> norm_num [physical, charge, chosen, leftoverPayment, accepts, leftover, highBit,
    gets, indicator]

-- The second buyer's surplus uses its true type for values and its report for acceptance. With
-- only the first item available and report `(true, false)`, the first item is bought at `1/64`:
-- a buyer who values it at `1/32` gains `1/64`, and one who values only the second item loses it.
example : offerUtility (fun j ↦ decide (j = .first)) (true, false) (true, false) = 1 / 64 := by
  norm_num [offerUtility, accepts, highBit, secondValue, leftoverPrice, indicator]

example : offerUtility (fun j ↦ decide (j = .first)) (false, true) (true, false) = -(1 / 64) := by
  norm_num [offerUtility, accepts, highBit, secondValue, leftoverPrice, indicator]

-- Truthfulness in expectation is not truthfulness for each realized coin result.
example : physicalUtility .first .high (physical .high (false, false) true) <
    physicalUtility .first .high (physical .left (false, false) true) := by
  norm_num [physicalUtility, physical, chosen, gets, value, charge, indicator]

example : average (fun t ↦ coinMean (leftoverCount t)) = 5 / 8 := mean_leftoverCount

example : jointAverage (fun t s ↦ coinMean (fun coin ↦ (physical t s coin).2 .second)) =
    5 / 1024 := physical_second_revenue

example : physicalRevenue = 3205 / 1024 := physical_revenue

end MathlibExtTest.GameTheory.MechanismDesign.ThreeTypeRevenue
