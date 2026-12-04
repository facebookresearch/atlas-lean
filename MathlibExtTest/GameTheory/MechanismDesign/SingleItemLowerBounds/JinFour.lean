/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFour

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFour

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

-- Atoms: the finite triangular laws carry the published monopoly quantiles at their tops.
example : acceptProb (triLaw jinFourθ₁) (1157 / 625) = 1459 / 5000 := jinFour_top_atoms.1

-- Support: nothing above the top `1.8512`.
example : acceptProb (triLaw jinFourθ₁) 2 = 0 := by
  rw [acceptProb_triLaw]; norm_num [jinFourθ₁]

-- The published strict `2.15`, in the extended benchmarks.
example : ENNReal.ofReal (215 / 100) * anonymousReserveBenchmark jinFourLaws <
    sequentialPostedPriceBenchmark jinFourLaws := by
  refine lt_of_le_of_lt ?_ jinFour_benchmark_gap.2.1
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by norm_num)) le_rfl

-- The limit value rounds to the published `2.1596`; the candidate reserve `v₁` to `1.0000`.
example : |jinFourSPM - 21596 / 10000| < 5 / 100000 := by
  have h := jinFourSPM_mem; rw [abs_lt]; constructor <;> linarith [h.1, h.2]

example : |∫ b, reserveReceipt (1157 / 625) b ∂Measure.pi jinFourLaws - 1| < 5 / 100000 := by
  rw [jinFour_reserveRevenue_v₁, abs_lt]; constructor <;> norm_num

-- A finite first price loses a little: `N = 1` earns half the value.
example : sequentialPostedPriceRevenue jinFourLaws 1 (jinFourOffers 1) = jinFourSPM / 2 := by
  rw [jinFour_offerRevenue (by norm_num)]; ring

-- The certificate is not vacuous: it fails at the bound `1`.
example : gridCheck 240 445 1 (fun m => jinFourCdfQ false ((m : ℚ) / 240))
    (fun m => jinFourCdfQ true ((m : ℚ) / 240)) = false := by decide +kernel

-- A finite offer never reaches the limit value: the benchmark bound is a supremum, not attained.
example : sequentialPostedPriceRevenue jinFourLaws 1 (jinFourOffers 1000000) < jinFourSPM :=
  jinFour_offerRevenue_lt (by norm_num)

/-! ## Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinFour_reserveRevenue_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jinFour_reserveRevenue_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinFour_benchmark_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jinFour_benchmark_gap

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.ofReal_jinFourSPM_le_benchmark' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ofReal_jinFourSPM_le_benchmark

end MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFour
