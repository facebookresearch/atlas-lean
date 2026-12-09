/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFourRatio

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFourRatio

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

-- The ratio rounds to the published `2.1596`.
example : |jinFourSPM / (anonymousReserveBenchmark jinFourLaws).toReal - 21596 / 10000| <
    5 / 100000 := by
  have h := jinFour_optimal_div_reserveBenchmark_mem
  rw [abs_lt]; constructor <;> linarith [h.1, h.2]

-- Negative control: the ratio is not the rounded decimal `2.1596` itself.
example : jinFourSPM / (anonymousReserveBenchmark jinFourLaws).toReal ≠ 21596 / 10000 := by
  have h := jinFour_optimal_div_reserveBenchmark_mem
  intro he
  rw [he] at h
  norm_num at h

-- Negative control: the ratio is strictly below the limit value `jinFourSPM`, since the best
-- reserve earns more than `1`.
example : jinFourSPM / (anonymousReserveBenchmark jinFourLaws).toReal < jinFourSPM := by
  have h := jinFour_optimal_div_reserveBenchmark_mem
  have hS : jinFourSPM = 539901330301 / 250000000000 := rfl
  rw [hS] at h ⊢
  linarith [h.2]

-- The sharp mechanism bound implies the coarser earlier bound `2.1597`.
example {p x : (Fin 4 → ℝ) → Fin 4 → ℝ} (hM : IsBayesianAdmissible jinFourLaws p x) :
    ENNReal.ofReal (∫ t, ∑ j, x t j ∂Measure.pi jinFourLaws) ≤
      ENNReal.ofReal (21597 / 10000) * anonymousReserveBenchmark jinFourLaws :=
  (jinFour_optimal_ratio_sharp.1 p x hM).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (by norm_num)) le_rfl)

/-! ## Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinFour_optimal_ratio_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jinFour_optimal_ratio_sharp

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinFour_optimal_div_reserveBenchmark_round' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jinFour_optimal_div_reserveBenchmark_round

end MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFourRatio
