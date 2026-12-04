/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFourReserve

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFourReserve

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

-- All three candidate reserves round to the published `1.0000`.
example : |∫ b, reserveReceipt (97 / 100) b ∂Measure.pi jinFourLaws - 1| < 5 / 100000 := by
  have h := jinFour_reserveRevenue_v₂_mem
  rw [abs_lt]; constructor <;> linarith [h.1, h.2]

example : |∫ b, reserveReceipt (7231 / 10000) b ∂Measure.pi jinFourLaws - 1| < 5 / 100000 := by
  have h := jinFour_reserveRevenue_v₃_mem
  rw [abs_lt]; constructor <;> linarith [h.1, h.2]

-- Negative controls: the reserve `v₂` earns strictly less than `1`, the reserve `v₃` strictly
-- more, so neither value is the exact decimal `1`.
example : ∫ b, reserveReceipt (97 / 100) b ∂Measure.pi jinFourLaws < 1 := by
  linarith [jinFour_reserveRevenue_v₂_mem.2]

example : 1 < ∫ b, reserveReceipt (7231 / 10000) b ∂Measure.pi jinFourLaws := by
  linarith [jinFour_reserveRevenue_v₃_mem.1]

-- The tail pieces at sample points: between `v₃` and `v₂`, between `v₂` and `v₁`, above `v₁`.
example : Measure.pi jinFourLaws {b | 4 / 5 < secondHighestBid b} =
    ENNReal.ofReal (jinFourLow (4 / 5)) :=
  jinFour_secondTail_low (by norm_num) (by norm_num)

example : Measure.pi jinFourLaws {b | 1 < secondHighestBid b} =
    ENNReal.ofReal (jinFourMid 1) :=
  jinFour_secondTail_mid (by norm_num) (by norm_num)

example : Measure.pi jinFourLaws {b | 2 < secondHighestBid b} = 0 :=
  jinFour_secondTail_high (by norm_num)

-- The partial fractions agree with the product form at a sample point.
example : jinFourLow 1 = ((1 * (1688063 / 2213125) + 1 * (297693 / 193100) +
    1688063 / 2213125 * (297693 / 193100)) * 1 + 1 * (1688063 / 2213125) * (297693 / 193100)) /
      ((1 + 1) * (1 + 1688063 / 2213125) * (1 + 297693 / 193100)) :=
  jinFourLow_eq one_pos

-- The anonymous reserve benchmark is strictly above `1`.
example : ENNReal.ofReal 1 < anonymousReserveBenchmark jinFourLaws :=
  lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by norm_num, by norm_num⟩)
    jinFour_one_lt_reserveBenchmark.1

/-! ## Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinFour_reserveRevenue_v₃_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jinFour_reserveRevenue_v₃_mem

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinFour_reserveRevenue_v₂_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jinFour_reserveRevenue_v₂_mem

end MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFourReserve
