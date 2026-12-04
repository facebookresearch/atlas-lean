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

-- The reserve `v₁` earns exactly `1`, so `1 ≤ AR ≤ 1.0018`.
example : ∫ b, reserveReceipt (15699 / 10000) b ∂Measure.pi jinThreeLaws = 1 :=
  jinThree_reserveRevenue_v₁

-- Atom: the second buyer's top atom has mass `1 / v₁²`.
example : acceptProb (triLaw jinThreeθ₁) (15699 / 10000) = 1 / (15699 / 10000) ^ 2 :=
  jinThree_top_atom

-- The sequential posted-price value rounds to the published `2.1361`.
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

-- A finite offer never reaches the limit value: the benchmark bound is a supremum, not attained.
example : sequentialPostedPriceRevenue jinThreeLaws 1 (jinThreeOffers 1000000) < jinThreeSPM :=
  jinThree_offerRevenue_lt (by norm_num)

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
