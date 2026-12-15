/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThreeRatio

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThreeRatio

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

-- The ratio rounds to the published `2.1361`.
example : |jinThreeSPM / (anonymousReserveBenchmark jinThreeLaws).toReal - 21361 / 10000| <
    5 / 100000 := by
  have h := jinThree_optimal_div_reserveBenchmark_round
  rw [abs_lt]; constructor <;> linarith [h.1, h.2]

-- Negative control: the ratio exceeds `2.13605`, so `2.136` is not an upper bound for it.
example : 2136 / 1000 < jinThreeSPM / (anonymousReserveBenchmark jinThreeLaws).toReal := by
  linarith [jinThree_optimal_div_reserveBenchmark_round.1]

-- A concrete instance of the approximation: some admissible mechanism earns more than `2.136`
-- times the benchmark.
example : ∃ p x, IsBayesianAdmissible jinThreeLaws p x ∧
    ENNReal.ofReal (2136 / 1000) * anonymousReserveBenchmark jinThreeLaws <
      ENNReal.ofReal (∫ t, ∑ j, x t j ∂Measure.pi jinThreeLaws) :=
  jinThree_optimal_ratio_sharp.2 _ (by norm_num) (by linarith [jinThreeSPM_mem.1])

/-! ## Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinThree_optimal_ratio_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jinThree_optimal_ratio_sharp

end MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinThreeRatio
