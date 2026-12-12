/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinOptimal

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinOptimal

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

-- The equal-revenue witness at a real price: `3` sells with probability `1 / 4`.
example : acceptProb triangularInfLaw 3 = 1 / (3 + 1) :=
  isEqualRevenueLaw_triangularInfLaw.acceptProb_eq 3 (by norm_num)

-- The finite buyers' top quantiles are the published `0.2918`, `0.6138` and `1`.
example : jinFourTopQuantiles = ![1459 / 5000, 3069 / 5000, 1] := by
  ext i
  fin_cases i <;> norm_num [jinFourTopQuantiles, jinFourθ₁, jinFourθ₂]

-- The four-buyer optimum rounds to the published `2.1596`, the three-buyer one to `2.1361`.
example : |jinFourSPM - 21596 / 10000| < 5 / 100000 := by
  have h := jinFourSPM_mem
  rw [abs_lt]; constructor <;> linarith [h.1, h.2]

example : |jinThreeSPM - 21361 / 10000| < 5 / 100000 := by
  have h := jinThreeSPM_mem
  rw [abs_lt]; constructor <;> linarith [h.1, h.2]

-- A real admissible witness: offers at the finite price `100` first earn `100 / 101` of the
-- supremum, strictly less.
example : ∫ t, ∑ j, (sequentialPostedPrice 1 (jinFourOffers 100)).pay t j
      ∂Measure.pi jinFourLaws = 100 / (100 + 1) * jinFourSPM ∧
    IsBayesianAdmissible jinFourLaws (sequentialPostedPrice 1 (jinFourOffers 100)).alloc
      (sequentialPostedPrice 1 (jinFourOffers 100)).pay :=
  ⟨jinFour_offerRevenue (by norm_num), jinFour_offers_isBayesianAdmissible (by norm_num)⟩

example : 100 / (100 + 1) * jinFourSPM < jinFourSPM :=
  (jinFour_offers_mem_optimalRevenue (by norm_num)).2

-- Negative control: `2.15955` is not an upper bound on admissible revenue.
example : ∃ p x, IsBayesianAdmissible jinFourLaws p x ∧
    215955 / 100000 < ∫ t, ∑ j, x t j ∂Measure.pi jinFourLaws := by
  obtain ⟨_, ⟨p, x, hM, hR⟩, hlt⟩ :=
    jinFour_isLUB_optimalRevenue.exists_between jinFourSPM_mem.1
  exact ⟨p, x, hM, hR ▸ hlt.1⟩

-- Negative control: no admissible mechanism reaches `2.15965`.
example {p x : (Fin 4 → ℝ) → Fin 4 → ℝ} (hM : IsBayesianAdmissible jinFourLaws p x) :
    ∫ t, ∑ j, x t j ∂Measure.pi jinFourLaws < 215965 / 100000 :=
  lt_of_le_of_lt (jinFour_optimalRevenue_le hM) jinFourSPM_mem.2

-- The three-buyer offers are admissible witnesses as well.
example : IsBayesianAdmissible jinThreeLaws (sequentialPostedPrice 1 (jinThreeOffers 7)).alloc
    (sequentialPostedPrice 1 (jinThreeOffers 7)).pay :=
  jinThree_offers_isBayesianAdmissible (by norm_num)

example : sequentialPostedPriceBenchmark jinThreeLaws = ENNReal.ofReal jinThreeSPM :=
  jinThree_sequentialPostedPriceBenchmark_eq

/-! ## Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinFour_optimal_ratio_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jinFour_optimal_ratio_mem

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinThree_optimal_ratio_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jinThree_optimal_ratio_mem

end MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinOptimal
