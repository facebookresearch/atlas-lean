/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThree

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThree

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

-- Reserve `v₁` earns `1`, giving the lower bound on AR. The grid certificate gives AR ≤ 1.0018.
example : ∫ b, reserveReceipt (15699 / 10000) b ∂Measure.pi jinThreeLaws = 1 :=
  jinThree_reserveRevenue_v₁

-- Atom: the second buyer's top atom has mass `1 / v₁²`.
example : acceptProb (triLaw jinThreeθ₁) (15699 / 10000) = 1 / (15699 / 10000) ^ 2 :=
  jinThree_top_atom

-- The constant in the fixed-order offer formula rounds to `2.1361`.
example : |jinThreeSPM - 21361 / 10000| < 5 / 100000 := by
  have h := jinThreeSPM_mem; rw [abs_lt]; constructor <;> linarith [h.1, h.2]

-- The gap in the extended benchmarks exceeds `2.13`.
example : ENNReal.ofReal (213 / 100) * anonymousReserveBenchmark jinThreeLaws <
    sequentialPostedPriceBenchmark jinThreeLaws := by
  refine lt_of_le_of_lt ?_ jinThree_benchmark_gap.2
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by norm_num)) le_rfl

-- The certificate is not vacuous: it fails at the bound `1`.
example : gridCheck 240 377 1 (fun m => jinThreeCdfQ false ((m : ℚ) / 240))
    (fun m => jinThreeCdfQ true ((m : ℚ) / 240)) = false := by decide +kernel

-- The family member `N = 10⁶` of `jinThreeOffers N` earns strictly less than `jinThreeSPM`;
-- this concerns only that family, not attainment of the benchmark by other offers.
example : sequentialPostedPriceRevenue jinThreeLaws 1 (jinThreeOffers 1000000) < jinThreeSPM :=
  jinThree_offerRevenue_lt (by norm_num)

-- At a zero first price the entire vector earns zero; at N = 1 it earns half the limit.
example : sequentialPostedPriceRevenue jinThreeLaws 1 (jinThreeOffers 0) = 0 ∧
    sequentialPostedPriceRevenue jinThreeLaws 1 (jinThreeOffers 1) = (1 / 2 : ℝ) * jinThreeSPM := by
  constructor
  · rw [jinThree_offerRevenue (by norm_num : (0 : ℝ) ≤ 0)]
    norm_num
  · rw [jinThree_offerRevenue (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num

-- The closed CDF at the finite top counts its atom; the strict one does not.
example : jinThreeCdfQ false (15699 / 10000) 1 = 1 ∧
    jinThreeCdfQ true (15699 / 10000) 1 = 1 - 1 / (15699 / 10000 : ℚ) ^ 2 := by decide +kernel

/-! ## Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinThree_reserveRevenue_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jinThree_reserveRevenue_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinThree_benchmark_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jinThree_benchmark_gap

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinThree_reserveRevenue_v₁' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jinThree_reserveRevenue_v₁

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.ofReal_jinThreeSPM_le_benchmark' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ofReal_jinThreeSPM_le_benchmark

end MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThree
