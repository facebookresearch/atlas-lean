/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFourReserveBenchmark

/-! # Checks for the best anonymous reserve in the four-buyer instance

The benchmark is attained at the fixed value `v₃`. A reserve just above `v₃` loses the sure sale
and earns strictly less, so the tie (a reserve equal to the value sells) matters. Above every
top the second-highest tail is `0` while the revenue is `r / (r + 1)`, positive and below `1`.
A concrete equal-revenue buyer with `TRI(2, 1/4)` witnesses the one-top statement.
-/

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFourReserveBenchmark

-- Positive: the benchmark is attained at `v₃`.
example : ∃ r, 0 ≤ r ∧ anonymousReserveRevenue jinFourLaws r =
    anonymousReserveBenchmark jinFourLaws :=
  ⟨7231 / 10000, by norm_num, by
    rw [jinFour_anonymousReserveRevenue_eq (by norm_num), jinFour_anonymousReserveBenchmark_eq]⟩

-- Positive: it is strictly above `1` and rounds to the published `1.0000`.
example : ENNReal.ofReal 1 < anonymousReserveBenchmark jinFourLaws :=
  lt_trans ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))
    jinFour_anonymousReserveBenchmark_mem.1

-- Tie control: a reserve just above the fixed value `v₃` earns strictly less.
example : anonymousReserveRevenue jinFourLaws (7232 / 10000) <
    anonymousReserveBenchmark jinFourLaws :=
  jinFour_anonymousReserveRevenue_lt_of_gt (by norm_num)

-- Tie control at the other tops: the reserves `v₂` and `v₁` are not optimal.
example : anonymousReserveRevenue jinFourLaws (97 / 100) <
    anonymousReserveBenchmark jinFourLaws :=
  jinFour_anonymousReserveRevenue_lt_of_gt (by norm_num)

example : anonymousReserveRevenue jinFourLaws (1157 / 625) <
    anonymousReserveBenchmark jinFourLaws :=
  jinFour_anonymousReserveRevenue_lt_of_gt (by norm_num)

-- Limit control: above every top the second-highest tail is zero but the revenue is not.
example : Measure.pi jinFourLaws {b | 2 < secondHighestBid b} = 0 ∧
    anonymousReserveRevenue jinFourLaws 2 = ENNReal.ofReal (2 / 3) := by
  refine ⟨jinFour_secondTail_high (by norm_num), ?_⟩
  rw [jinFour_anonymousReserveRevenue_of_gt_top (by norm_num)]
  norm_num

-- Limit control: reserves far above the tops approach `1` but never reach the benchmark.
example : anonymousReserveRevenue jinFourLaws 999 = ENNReal.ofReal (999 / 1000) ∧
    anonymousReserveRevenue jinFourLaws 999 < anonymousReserveBenchmark jinFourLaws := by
  refine ⟨?_, jinFour_anonymousReserveRevenue_lt_of_gt (by norm_num)⟩
  rw [jinFour_anonymousReserveRevenue_of_gt_top (by norm_num)]
  norm_num

/-! ## Three buyers -/

/-- `TRI(2, 1/4)`: `r = v q / (1 - q) = 2/3`, the monopoly quantile `1 / v²` of Jin et al.'s
three-buyer construction. -/
noncomputable def tri2 : TriParam := ⟨2, 2 / 3, by norm_num, by norm_num⟩

/-- The equal-revenue buyer with `TRI(2, 1/4)`: a concrete instance with one finite top. -/
noncomputable def twoLaws : Fin 2 → Measure ℝ := ![triangularInfLaw, triLaw tri2]

instance (i : Fin 2) : IsProbabilityMeasure (twoLaws i) := by
  fin_cases i
  · change IsProbabilityMeasure triangularInfLaw; infer_instance
  · change IsProbabilityMeasure (triLaw tri2); infer_instance

theorem twoLaws_isLaw :
    ∀ i, (![ReserveBuyer.equalRevenue, ReserveBuyer.tri tri2] i).IsLaw (twoLaws i) := by
  intro i
  fin_cases i
  · exact fun _ ht => ⟨triangularInfLaw_real_Iic ht, triangularInfLaw_real_Iio ht⟩
  · rfl

theorem twoLaws_tops :
    reserveTops ![ReserveBuyer.equalRevenue, ReserveBuyer.tri tri2] = {2} := by
  ext v
  simp [reserveTops, ReserveBuyer.tops, Fin.exists_fin_succ, tri2]

theorem twoLaws_unique :
    ∀ j, (![ReserveBuyer.equalRevenue, ReserveBuyer.tri tri2] : Fin 2 → ReserveBuyer) j =
      ReserveBuyer.equalRevenue → j = 0 := by
  intro j hj
  fin_cases j <;> simp_all

-- Concrete: the top of `TRI(2, 1/4)` earns exactly `1` next to the equal-revenue buyer.
theorem twoLaws_revenue_top : anonymousReserveRevenue twoLaws 2 = 1 := by
  rw [anonymousReserveRevenue_eq _ (by norm_num), ofReal_mul_pi_le_highestBid _ (by norm_num),
    setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 2 < t) =>
      pi_lt_secondHighestBid_eq_zero_of_lt_tops twoLaws_isLaw
        (fun i j hi hj => by fin_cases i <;> fin_cases j <;> simp_all) (by linarith)
        (by simpa [twoLaws_tops] using ht),
    MeasureTheory.lintegral_zero, add_zero, Fin.prod_univ_two]
  have h0 : ((twoLaws 0) (Iio 2)).toReal = 2 / 3 := by
    change (triangularInfLaw (Iio 2)).toReal = 2 / 3
    have := triangularInfLaw_real_Iio (t := 2) (by norm_num)
    simp only [measureReal_def] at this
    rw [this]; norm_num
  have h1 : ((twoLaws 1) (Iio 2)).toReal = 3 / 4 := by
    change ((triLaw tri2) (Iio 2)).toReal = 3 / 4
    rw [triLaw_Iio]; norm_num [tri2, triG]
  rw [h0, h1]
  norm_num

-- Positive witness of the one-equal-revenue statement: the benchmark is exactly `1`, attained
-- at the top `2`, and a reserve above the top earns strictly less.
example : anonymousReserveBenchmark twoLaws = 1 ∧ anonymousReserveRevenue twoLaws 2 = 1 ∧
    anonymousReserveRevenue twoLaws 3 < 1 := by
  have hnn : ∀ v ∈ reserveTops ![ReserveBuyer.equalRevenue, ReserveBuyer.tri tri2], 0 ≤ v := by
    rw [twoLaws_tops]; intro v hv; rw [Finset.mem_singleton] at hv; rw [hv]; norm_num
  refine ⟨anonymousReserveBenchmark_eq_one_of_tops_le_one twoLaws_isLaw hnn (i₀ := 0) rfl
      twoLaws_unique fun v hv => ?_, twoLaws_revenue_top,
    anonymousReserveRevenue_lt_one_of_lt_tops twoLaws_isLaw (i₀ := 0) rfl twoLaws_unique
      (by norm_num) fun v hv => ?_⟩
  · rw [twoLaws_tops, Finset.mem_singleton] at hv
    rw [hv, twoLaws_revenue_top]
  · rw [twoLaws_tops, Finset.mem_singleton] at hv
    rw [hv]; norm_num

-- The three-buyer statement `threeBuyer_anonymousReserveBenchmark_eq_one` is conditional on both
-- tops earning `1`; it is exercised on Jin et al.'s actual three-buyer instance, where both
-- revenues are proved, in a separate unit. (For `TRI(2, 1/4)` with a point mass at `1/2` the
-- point-mass top earns `1/2 + 2 log(8/7) ≈ 0.767`, so that instance does not satisfy it.)

/-! ## Axioms -/

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinFour_anonymousReserveBenchmark_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jinFour_anonymousReserveBenchmark_eq

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinFour_anonymousReserveRevenue_lt_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jinFour_anonymousReserveRevenue_lt_of_gt

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousReserveBenchmark_eq_one_of_tops_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anonymousReserveBenchmark_eq_one_of_tops_le_one

end MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFourReserveBenchmark
