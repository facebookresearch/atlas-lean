/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.CappedEqualRevenue

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.CappedEqualRevenue

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! ## The case `n = 2`, `H = 4` -/

-- Support and atom: the capped value lies in `[1, 4]`; the top atom has mass `1 / 4`, and below
-- the cap each price `p ∈ [1, 4]` is accepted with probability exactly `1 / p`.
example : ∀ᵐ x ∂cappedEqualRevenueLaw 4, x ∈ Icc 1 4 := ae_cappedEqualRevenueLaw_mem (by norm_num)

example : (cappedEqualRevenueLaw 4).real {4} = 1 / 4 := cappedEqualRevenue_four.1

example : (cappedEqualRevenueLaw 4).real (Ici 2) = 1 / 2 :=
  cappedEqualRevenueLaw_real_Ici (by norm_num) (by norm_num)

-- Nothing is above the cap.
example : (cappedEqualRevenueLaw 4).real (Iio 5) = 1 :=
  cappedEqualRevenueLaw_real_Iio_of_lt (by norm_num)

-- The offers `4` then `1` earn `7 / 4`.
example :
    sequentialPostedPriceRevenue (cappedEqualRevenueLaws 4) 1 (cappedEqualRevenueOffers 4) =
      7 / 4 := cappedEqualRevenue_four.2

-- Negative control: the offers do not earn the limit factor's value `2`.
example :
    sequentialPostedPriceRevenue (cappedEqualRevenueLaws 4) 1 (cappedEqualRevenueOffers 4) ≠
      2 := by
  rw [cappedEqualRevenue_four.2]
  norm_num

-- A price inside `(1, H]` also earns exactly `1`, through the equal-revenue tail.
example : ∫ b, anonymousReceipt 2 b ∂Measure.pi (cappedEqualRevenueLaws 4) = 1 := by
  rw [expectedAnonymousRevenue_eq]
  simp only [Fin.prod_univ_two, cappedEqualRevenueLaws, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
  rw [cappedEqualRevenueLaw_real_Iio_of_mem (by norm_num) (by norm_num)]
  simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]

-- Reserve receipts at `H = 4`: the reserve `1` and the reserve `2` inside `(1, H]` each earn
-- exactly `1`, and a reserve above the cap sells nothing.
example : ∫ b, reserveReceipt 1 b ∂Measure.pi (cappedEqualRevenueLaws 4) = 1 :=
  cappedEqualRevenue_reserveRevenue_one (by norm_num)

example : ∫ b, reserveReceipt 2 b ∂Measure.pi (cappedEqualRevenueLaws 4) = 1 := by
  rw [integral_reserveReceipt_of_secondHighestBid_le _
    (cappedEqualRevenue_secondHighestBid_le (by norm_num)) (by norm_num) (by norm_num),
    Fin.prod_univ_two]
  simp only [cappedEqualRevenueLaws, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue]
  rw [cappedEqualRevenueLaw_real_Iio_of_mem (by norm_num) (by norm_num)]
  norm_num [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]

example : ∫ b, reserveReceipt 5 b ∂Measure.pi (cappedEqualRevenueLaws 4) = 0 := by
  rw [integral_reserveReceipt_of_secondHighestBid_le _
    (cappedEqualRevenue_secondHighestBid_le (by norm_num)) (by norm_num) (by norm_num),
    Fin.prod_univ_two]
  simp only [cappedEqualRevenueLaws, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue]
  rw [cappedEqualRevenueLaw_real_Iio_of_lt (by norm_num)]
  norm_num [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]

-- The landed benchmark lower bound gives the weak inequality `AR(1) ≤` the anonymous reserve
-- benchmark (they are equal at `H = 4`); it takes `0 ≤ r` but no almost sure bound.
example : ENNReal.ofReal (∫ b, reserveReceipt 1 b ∂Measure.pi (cappedEqualRevenueLaws 4)) ≤
    anonymousReserveBenchmark (cappedEqualRevenueLaws 4) :=
  ofReal_integral_reserveReceipt_le_benchmark (cappedEqualRevenueLaws 4) zero_le_one

-- Negative control: the anonymous reserve benchmark at `H = 4` is `1`, not `2`.
example : anonymousReserveBenchmark (cappedEqualRevenueLaws 4) ≠ ENNReal.ofReal 2 := by
  rw [(cappedEqualRevenue_exact_benchmarks (by norm_num)).2.1, ← ENNReal.ofReal_one]
  intro h
  have := (ENNReal.ofReal_eq_ofReal_iff zero_le_one (by norm_num)).1 h
  norm_num at this

-- The exact extended benchmarks at `H = 4`.
example : anonymousPricingBenchmark (cappedEqualRevenueLaws 4) = 1 ∧
    anonymousReserveBenchmark (cappedEqualRevenueLaws 4) = 1 ∧
    ENNReal.ofReal (7 / 4) ≤ sequentialPostedPriceBenchmark (cappedEqualRevenueLaws 4) := by
  have h := cappedEqualRevenue_exact_benchmarks (H := 4) (by norm_num)
  norm_num at h ⊢
  exact h

-- Every factor below `2` is exceeded by some member of the family (here `1.99`)...
example : ∃ H, 1 ≤ H ∧ (199 / 100 : ℝ) < 2 - 1 / H := exists_cappedEqualRevenue_gt (by norm_num)

-- ...but at `H = 4` the factor `2` fails: twice the best anonymous price exceeds the offers.
example :
    ¬ 2 * ∫ b, anonymousReceipt 1 b ∂Measure.pi (cappedEqualRevenueLaws 4) ≤
      sequentialPostedPriceRevenue (cappedEqualRevenueLaws 4) 1 (cappedEqualRevenueOffers 4) := by
  rw [cappedEqualRevenue_anonymousRevenue_one (by norm_num), cappedEqualRevenue_four.2]
  norm_num

-- A price above the cap sells nothing: the bound `1` is a best-price value, not a value at every
-- price.
example : ∫ b, anonymousReceipt 5 b ∂Measure.pi (cappedEqualRevenueLaws 4) = 0 := by
  rw [expectedAnonymousRevenue_eq]
  simp only [Fin.prod_univ_two, cappedEqualRevenueLaws, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
  rw [cappedEqualRevenueLaw_real_Iio_of_lt (by norm_num)]
  simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]

/-! ## The bundled guarantees at `H = 4` -/

-- Regularity, DSIC and individual rationality, projected from the instance.
example : IsRegular (cappedEqualRevenueLaws 4 0) :=
  (cappedEqualRevenue_instance (by norm_num)).1 0

example : (sequentialPostedPrice 1 (cappedEqualRevenueOffers 4)).IsDSIC :=
  (cappedEqualRevenue_instance (by norm_num)).2.1

example : (sequentialPostedPrice 1 (cappedEqualRevenueOffers 4)).IsIndividuallyRational :=
  (cappedEqualRevenue_instance (by norm_num)).2.2.1

-- The greatest anonymous-price revenue bounds a negative price, and the greatest reserve revenue
-- bounds the reserve `2`.
example : ∫ b, anonymousReceipt (-3) b ∂Measure.pi (cappedEqualRevenueLaws 4) ≤ 1 :=
  (cappedEqualRevenue_instance (by norm_num)).2.2.2.2.1.2 ⟨-3, rfl⟩

example : ∫ b, reserveReceipt 2 b ∂Measure.pi (cappedEqualRevenueLaws 4) ≤ 1 :=
  (cappedEqualRevenue_instance (by norm_num)).2.2.2.2.2.2 ⟨2, by norm_num, rfl⟩

-- Both gap inequalities, at the price `2` and the reserve `2`, each of which earns `1`: the
-- offers' `7 / 4` is at least `7 / 4` times each (with equality).
example : (2 - 1 / 4 : ℝ) * ∫ b, anonymousReceipt 2 b ∂Measure.pi (cappedEqualRevenueLaws 4) ≤
    7 / 4 := by
  have h := (cappedEqualRevenue_gap (H := 4) (by norm_num)).1 2
  rwa [cappedEqualRevenue_four.2] at h

example : (2 - 1 / 4 : ℝ) * ∫ b, reserveReceipt 2 b ∂Measure.pi (cappedEqualRevenueLaws 4) ≤
    7 / 4 := by
  have h := (cappedEqualRevenue_gap (H := 4) (by norm_num)).2 2 (by norm_num)
  rwa [cappedEqualRevenue_four.2] at h

/-! ## Caps below `1` and signed prices -/

/-- For a cap `H ≤ 1` the capped value is `H` at every sampled draw, so no mass lies below any
`p ≤ H`. -/
private theorem law_real_Iio_eq_zero {H p : ℝ} (hH : H ≤ 1) (hp : p ≤ H) :
    (cappedEqualRevenueLaw H).real (Iio p) = 0 := by
  rw [cappedEqualRevenueLaw, map_unitUniform_real (measurable_cappedEqualRevenueValue H)
    measurableSet_Iio]
  refine unitUniform_real_of_inter_eq_empty ?_
    (measurable_cappedEqualRevenueValue H measurableSet_Iio)
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_and]
  intro hu hu'
  have h1 : 0 < 1 - u := by linarith [hu'.2]
  have h2 : 1 ≤ 1 / (1 - u) := by rw [le_div_iff₀ h1]; linarith [hu'.1]
  have : H ≤ cappedEqualRevenueValue H u := le_min le_rfl (hH.trans h2)
  linarith

-- At `H = 1 / 2` bidder `0` is worth `1 / 2`: the offers `1 / 2` then `1` earn `1 / 2` (bidder
-- `0` buys), while the price `1` earns `1` (bidder `1` buys). The ratio is `1 / 2`, so
-- `2 - 1 / H` (here `0`) is not the offers' ratio below `H = 1`, although the numerical
-- inequality `2 - 1 / H < 2` still holds.
example : sequentialPostedPriceRevenue (cappedEqualRevenueLaws (1 / 2)) 1
    (cappedEqualRevenueOffers (1 / 2)) = 1 / 2 := by
  rw [sequentialPostedPriceRevenue_one_eq]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, cappedEqualRevenueOffers,
    cappedEqualRevenueLaws, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, lt_self_iff_false, ite_false, Fin.zero_lt_one, ite_true,
    not_lt_zero, mul_one, one_mul]
  rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio,
    law_real_Iio_eq_zero (by norm_num) le_rfl]
  simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]

example : ∫ b, anonymousReceipt 1 b ∂Measure.pi (cappedEqualRevenueLaws (1 / 2)) = 1 := by
  rw [expectedAnonymousRevenue_eq]
  simp only [Fin.prod_univ_two, cappedEqualRevenueLaws, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
  rw [cappedEqualRevenueLaw_real_Iio_of_lt (by norm_num)]
  simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]

example : (2 - 1 / (1 / 2) : ℝ) = 0 ∧ (2 - 1 / (1 / 2) : ℝ) < 2 :=
  ⟨by norm_num, cappedEqualRevenue_ratio_lt_two (by norm_num)⟩

-- The anonymous-price bound below the cap `1` and at a negative price: at `H = 1 / 2` the price
-- `-3` earns exactly `-3`, within the bound `1`.
example : ∫ b, anonymousReceipt (-3) b ∂Measure.pi (cappedEqualRevenueLaws (1 / 2)) = -3 := by
  rw [expectedAnonymousRevenue_eq]
  simp only [Fin.prod_univ_two, cappedEqualRevenueLaws, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
  rw [law_real_Iio_eq_zero (by norm_num) (by norm_num)]
  simp

example : ∫ b, anonymousReceipt (-3) b ∂Measure.pi (cappedEqualRevenueLaws (1 / 2)) ≤ 1 :=
  cappedEqualRevenue_anonymousRevenue_le (1 / 2) (-3)

-- A negative cap: at `H = -1` bidder `0` is worth `-1`, the price `2` sells to no one, and the
-- price `-3` earns `-3`; both are within the bound.
example : ∫ b, anonymousReceipt 2 b ∂Measure.pi (cappedEqualRevenueLaws (-1)) = 0 := by
  rw [expectedAnonymousRevenue_eq]
  simp only [Fin.prod_univ_two, cappedEqualRevenueLaws, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
  rw [cappedEqualRevenueLaw_real_Iio_of_lt (by norm_num)]
  simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]

example : ∫ b, anonymousReceipt (-3) b ∂Measure.pi (cappedEqualRevenueLaws (-1)) = -3 := by
  rw [expectedAnonymousRevenue_eq]
  simp only [Fin.prod_univ_two, cappedEqualRevenueLaws, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
  rw [law_real_Iio_eq_zero (by norm_num) (by norm_num)]
  simp

example : ∫ b, anonymousReceipt (-3) b ∂Measure.pi (cappedEqualRevenueLaws (-1)) ≤ 1 :=
  cappedEqualRevenue_anonymousRevenue_le (-1) (-3)

/-! ## Regularity is not automatic -/

/-- A two-point law with separated atoms (`1` with probability `9 / 10`, `10` with probability
`1 / 10`) is not regular: its revenue curve drops between two quantiles where it equals `1`. -/
private noncomputable def twoPoint : Measure ℝ :=
  (9 / 10 : ENNReal) • Measure.dirac 1 + (1 / 10 : ENNReal) • Measure.dirac 10

private theorem twoPoint_Ici (p : ℝ) :
    twoPoint.real (Ici p) = if p ≤ 1 then 1 else if p ≤ 10 then 1 / 10 else 0 := by
  have h9 : (9 / 10 : ENNReal) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have h1' : (1 / 10 : ENNReal) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have hm : twoPoint (Ici p) = (9 / 10 : ENNReal) * (Ici p).indicator 1 1 +
      (1 / 10 : ENNReal) * (Ici p).indicator 1 10 := by
    simp [twoPoint, Measure.dirac_apply' _ measurableSet_Ici]
  rw [measureReal_def, hm]
  split_ifs with h1 h2
  · have : p ≤ 10 := by linarith
    rw [indicator_of_mem (show (1 : ℝ) ∈ Ici p from h1),
      indicator_of_mem (show (10 : ℝ) ∈ Ici p from this)]
    simp only [Pi.one_apply, mul_one]
    rw [ENNReal.toReal_add h9 h1', ENNReal.toReal_div, ENNReal.toReal_div]
    norm_num
  · rw [indicator_of_notMem (show (1 : ℝ) ∉ Ici p by simpa using h1),
      indicator_of_mem (show (10 : ℝ) ∈ Ici p from h2)]
    simp only [Pi.one_apply, mul_one, mul_zero, zero_add]
    rw [ENNReal.toReal_div]
    norm_num
  · rw [indicator_of_notMem (show (1 : ℝ) ∉ Ici p by simpa using h1),
      indicator_of_notMem (show (10 : ℝ) ∉ Ici p by simpa using h2)]
    simp

private theorem twoPoint_curve {q c : ℝ} (h : {p | q ≤ twoPoint.real (Ici p)} = Iic c) :
    revenueCurve twoPoint q = q * c := by
  rw [revenueCurve, quantilePrice_eq_of_setOf_eq_Iic h]

example : ¬ IsRegular twoPoint := by
  intro hreg
  have hset : ∀ q : ℝ, 1 / 10 < q → q ≤ 1 → {p | q ≤ twoPoint.real (Ici p)} = Iic 1 := by
    intro q hq0 hq1
    ext p
    simp only [mem_ofPred_eq, mem_Iic, twoPoint_Ici]
    split_ifs with h1 h2
    · exact ⟨fun _ => h1, fun _ => hq1⟩
    · exact ⟨fun h => absurd h (by linarith), fun h => absurd h h1⟩
    · exact ⟨fun h => absurd h (by linarith), fun h => absurd h h1⟩
  have hset10 : {p | (1 / 10 : ℝ) ≤ twoPoint.real (Ici p)} = Iic 10 := by
    ext p
    simp only [mem_ofPred_eq, mem_Iic, twoPoint_Ici]
    split_ifs with h1 h2
    · exact ⟨fun _ => by linarith, fun _ => by norm_num⟩
    · exact ⟨fun _ => h2, fun _ => le_rfl⟩
    · exact ⟨fun h => absurd h (by norm_num), fun h => absurd h h2⟩
  have hlo := twoPoint_curve hset10
  have hhi := twoPoint_curve (hset 1 (by norm_num) le_rfl)
  have hmid := twoPoint_curve (hset (11 / 20) (by norm_num) (by norm_num))
  have hconc : ConcaveOn ℝ (Ioc 0 1) (revenueCurve twoPoint) := hreg
  have hc := hconc.2 (show (1 / 10 : ℝ) ∈ Ioc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Ioc 0 1 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [show (1 / 2 : ℝ) * (1 / 10) + 1 / 2 * 1 = 11 / 20 by norm_num, hmid, hlo, hhi] at hc
  norm_num at hc


/-! ## Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.cappedEqualRevenue_instance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cappedEqualRevenue_instance

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.cappedEqualRevenue_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cappedEqualRevenue_gap

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.cappedEqualRevenue_exact_benchmarks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cappedEqualRevenue_exact_benchmarks

end MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.CappedEqualRevenue
