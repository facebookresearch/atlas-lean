/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.ReserveTail

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.ReserveTail

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! ## The second-highest bid -/

-- With bids `3, 1, 2`, the second-highest bid is at most `2` but not at most `3 / 2`.
example : secondHighestBid ![(3 : ℝ), 1, 2] ≤ 2 := by
  refine secondHighestBid_le_of_forall_ne (by norm_num) 0 fun j hj => ?_
  fin_cases j <;> simp_all

example : ¬ secondHighestBid ![(3 : ℝ), 1, 2] ≤ 3 / 2 := by
  rw [not_le, lt_secondHighestBid_iff (by norm_num)]
  exact ⟨0, 2, by decide, by norm_num, by norm_num⟩

/-! ## Point masses: the reserve auction is a posted price above the second value -/

private noncomputable def twoPoints : Fin 2 → Measure ℝ := ![Measure.dirac 2, Measure.dirac 1]

private instance (i : Fin 2) : IsProbabilityMeasure (twoPoints i) := by
  fin_cases i
  · change IsProbabilityMeasure (Measure.dirac (2 : ℝ)); infer_instance
  · change IsProbabilityMeasure (Measure.dirac (1 : ℝ)); infer_instance

private theorem twoPoints_ae : ∀ᵐ b ∂Measure.pi twoPoints, b 0 = 2 ∧ b 1 = 1 := by
  have h := ae_forall_mem_of_ae twoPoints (s := ![{2}, {1}]) (by
    intro i
    fin_cases i
    · exact (ae_dirac_iff (measurableSet_singleton 2)).mpr rfl
    · exact (ae_dirac_iff (measurableSet_singleton 1)).mpr rfl)
  filter_upwards [h] with b hb
  exact ⟨by simpa using hb 0, by simpa using hb 1⟩

private theorem twoPoints_second : ∀ᵐ b ∂Measure.pi twoPoints, secondHighestBid b ≤ 1 := by
  filter_upwards [twoPoints_ae] with b hb
  refine secondHighestBid_le_of_forall_ne zero_le_one 0 fun j hj => ?_
  fin_cases j <;> simp_all

-- The reserve `3 / 2` lies above the second value `1`: it sells to the value-`2` buyer at the
-- reserve, so it earns exactly `3 / 2`.
example : ∫ b, reserveReceipt (3 / 2) b ∂Measure.pi twoPoints = 3 / 2 := by
  rw [integral_reserveReceipt_of_secondHighestBid_le twoPoints twoPoints_second (by norm_num)
    (by norm_num), Fin.prod_univ_two]
  change (3 / 2 : ℝ) * (1 - (Measure.dirac (2 : ℝ)).real (Iio (3 / 2)) *
    (Measure.dirac (1 : ℝ)).real (Iio (3 / 2))) = 3 / 2
  simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]
  norm_num

-- Boundary: a reserve exactly at the top atom `2` still sells (ties buy).
example : ∫ b, reserveReceipt 2 b ∂Measure.pi twoPoints = 2 := by
  rw [integral_reserveReceipt_of_secondHighestBid_le twoPoints twoPoints_second (by norm_num)
    (by norm_num), Fin.prod_univ_two]
  change (2 : ℝ) * (1 - (Measure.dirac (2 : ℝ)).real (Iio 2) *
    (Measure.dirac (1 : ℝ)).real (Iio 2)) = 2
  simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]

-- The extended benchmark is bounded by a uniform real bound, and bounds anonymous pricing.
example : anonymousReserveBenchmark twoPoints ≤ ENNReal.ofReal 2 := by
  refine anonymousReserveBenchmark_le_ofReal twoPoints twoPoints_second fun r hr => ?_
  refine (integral_mono_ae (integrable_reserveReceipt_of_secondHighestBid_le twoPoints
    twoPoints_second hr) (integrable_const (2 : ℝ)) ?_).trans (by simp)
  filter_upwards [twoPoints_ae, twoPoints_second] with b hb hp
  rw [reserveReceipt_eq_ite hr]
  split_ifs with h
  · have hb2 : highestBid b ≤ 2 := by
      refine (Finset.sup_le fun i _ => ?_ : _ ≤ (2 : NNReal))
      fin_cases i <;> simp [hb.1, hb.2]
    exact max_le (h.trans hb2) (hp.trans (by norm_num))
  · norm_num

example : anonymousPricingBenchmark twoPoints ≤ anonymousReserveBenchmark twoPoints :=
  anonymousPricingBenchmark_le_anonymousReserveBenchmark twoPoints

/-! ## Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.reserveRevenue_le_of_grid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reserveRevenue_le_of_grid

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousReserveBenchmark_le_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms anonymousReserveBenchmark_le_ofReal

end MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.ReserveTail
