/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThreeReserveBenchmark

/-! # Checks for the best anonymous reserve revenue in the three-buyer instance

The benchmark is exactly `1` and both finite tops attain it. Above every top the second-highest
tail is `0` while the revenue is `r / (r + 1)`: positive, increasing to `1`, never equal to it.
-/

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThreeReserveBenchmark

-- Positive: the benchmark is exactly `1`, attained at both finite tops.
example : anonymousReserveBenchmark jinThreeLaws = 1 := by
  rw [jinThree_anonymousReserveBenchmark_eq, ENNReal.ofReal_one]

example : anonymousReserveRevenue jinThreeLaws (15699 / 10000) =
    anonymousReserveBenchmark jinThreeLaws ∧
      anonymousReserveRevenue jinThreeLaws jinThreeV₂ = anonymousReserveBenchmark jinThreeLaws := by
  rw [jinThree_anonymousReserveBenchmark_eq, ENNReal.ofReal_one]
  exact ⟨jinThree_anonymousReserveRevenue_v₁, jinThree_anonymousReserveRevenue_v₂⟩

-- Limit control: above the tops the second-highest tail is zero but the revenue is `2/3`.
example : Measure.pi jinThreeLaws {b | 2 < secondHighestBid b} = 0 ∧
    anonymousReserveRevenue jinThreeLaws 2 = ENNReal.ofReal (2 / 3) := by
  refine ⟨jinThree_secondTail_eq_zero (by norm_num), ?_⟩
  rw [jinThree_anonymousReserveRevenue_of_gt_top (by norm_num)]
  norm_num

-- Limit control: far above the tops the revenue approaches `1` but stays below it.
example : anonymousReserveRevenue jinThreeLaws 999 = ENNReal.ofReal (999 / 1000) ∧
    anonymousReserveRevenue jinThreeLaws 999 < anonymousReserveBenchmark jinThreeLaws := by
  refine ⟨?_, ?_⟩
  · rw [jinThree_anonymousReserveRevenue_of_gt_top (by norm_num)]
    norm_num
  · rw [jinThree_anonymousReserveBenchmark_eq, ENNReal.ofReal_one]
    exact jinThree_anonymousReserveRevenue_lt_one (by norm_num)

/-! ## Axioms -/

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinThree_anonymousReserveBenchmark_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jinThree_anonymousReserveBenchmark_eq

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinThree_anonymousReserveRevenue_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jinThree_anonymousReserveRevenue_lt_one

end MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThreeReserveBenchmark
