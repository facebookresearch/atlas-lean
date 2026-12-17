/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FiniteSupportMenuRevenue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MeasureTheory
open scoped ENNReal NNReal
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue

private noncomputable def axisSupport : Finset (Valuation (Fin 2)) :=
  {axisValue 0 1, axisValue 1 3}

private theorem ae_axisSupport : ∀ᵐ v ∂twoAxisLaw 3, v ∈ axisSupport := by
  rw [ae_iff]
  simp [twoAxisLaw, axisSupport]

-- The existing correlated prior has actual unrestricted signed OPT 3/2, not its bundle revenue 1.
example :
    (⨆ M : MeasurableSellingMechanism (additiveValue (ι := Fin 2)),
      M.expectedRevenue (twoAxisLaw 3)) = ((3 / 2 : ℝ≥0) : ℝ≥0∞) := by
  have hne : axisValue 0 1 ≠ axisValue 1 3 := by
    intro h
    have h0 := congrFun h 0
    norm_num [axisValue] at h0
  have hcard : axisSupport.card = 2 := by simp [axisSupport, hne]
  rw [iSup_expectedRevenue_eq_menuRevenue_of_ae_mem _ _ ae_axisSupport, hcard,
    menuRevenue_twoAxisLaw 3 (by norm_num)]
  congr 2
  norm_num

private noncomputable def halfAlloc : Fin 1 → Set.Icc (0 : ℝ) 1 :=
  fun _ => ⟨1 / 2, by constructor <;> norm_num⟩

private def fullAlloc : Fin 1 → Set.Icc (0 : ℝ) 1 :=
  fun _ => ⟨1, zero_le_one, le_rfl⟩

private noncomputable def strictThreshold :
    MeasurableSellingMechanism (additiveValue (ι := Fin 1)) where
  alloc v := if 2 < v 0 then fullAlloc else halfAlloc
  payment v := if 2 < v 0 then 1 else 0
  measurable_alloc := measurable_const.ite
    (measurableSet_lt measurable_const (measurable_pi_apply 0)) measurable_const
  measurable_payment := measurable_const.ite
    (measurableSet_lt measurable_const (measurable_pi_apply 0)) measurable_const
  dsic v r := by
    by_cases hv : 2 < v 0 <;> by_cases hr : 2 < r 0
    · simp [hv, hr]
    · have h : (2 : ℝ) < (v 0 : ℝ) := by exact_mod_cast hv
      simp [hv, hr, additiveValue, fullAlloc, halfAlloc]
      linarith
    · have h : (v 0 : ℝ) ≤ 2 := by exact_mod_cast le_of_not_gt hv
      simp [hv, hr, additiveValue, fullAlloc, halfAlloc]
      linarith
    · simp [hv, hr]
  ir v := by
    by_cases hv : 2 < v 0
    · have h : (1 : ℝ≥0) ≤ v 0 := (by norm_num : (1 : ℝ≥0) ≤ 2).trans hv.le
      simpa [hv, additiveValue, fullAlloc] using h
    · simp [hv, additiveValue, halfAlloc]

private def val (x : ℝ≥0) : Valuation (Fin 1) := fun _ => x

private noncomputable def freeHalf : Offer (Fin 1) :=
  ⟨fun _ => 1 / 2, fun _ => by norm_num, 0⟩

-- At value 2 the direct rule gives half an item for free, not opt-out. The paid full item
-- gives the same utility 1. The two offers are both chosen somewhere by the original rule.
example : strictThreshold.payment (val 2) = 0 ∧ strictThreshold.alloc (val 2) = halfAlloc ∧
    strictThreshold.payment (val 3) = 1 ∧ strictThreshold.alloc (val 3) = fullAlloc ∧
    utility (val 2) (some freeHalf) = 1 ∧ utility (val 2) (some (bundleOffer 1)) = 1 := by
  norm_num [strictThreshold, val, freeHalf, bundleOffer, utility, Fin.sum_univ_one]

open scoped Classical in
private theorem selects_full (N : Menu (Fin 1)) (hN : N.offers = {freeHalf, bundleOffer 1})
    (x : ℝ≥0) (hx : x = 2 ∨ x = 3) : N.select (val x) = some (bundleOffer 1) := by
  have hpaid : Available N.offers (some (bundleOffer 1)) := by
    change bundleOffer 1 ∈ N.offers
    simp [hN]
  have h := (N.isChoice (val x)).2 _ hpaid
  have hc := (N.isChoice (val x)).1
  cases hs : N.select (val x) with
  | none =>
    rw [hs] at h
    have hh := h.1
    rcases hx with rfl | rfl <;> norm_num [utility, val, bundleOffer, Fin.sum_univ_one] at hh
  | some e =>
    rw [hs] at h hc
    change e ∈ N.offers at hc
    rw [hN] at hc
    rcases Finset.mem_insert.mp hc with rfl | he
    · have he : utility (val x) (some (bundleOffer 1)) = utility (val x) (some freeHalf) := by
        apply h.1.antisymm
        rcases hx with rfl | rfl <;>
          norm_num [utility, val, freeHalf, bundleOffer, Fin.sum_univ_one]
      have hwrong := h.2 he
      norm_num [price, freeHalf, bundleOffer] at hwrong
    · exact congrArg some (Finset.mem_singleton.mp he)

private noncomputable def tieLaw : Measure (Valuation (Fin 1)) :=
  ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (val 2) +
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (val 3)

private theorem tieLaw_integral (f : Valuation (Fin 1) → ℝ≥0∞) :
    ∫⁻ v, f v ∂tieLaw = ((1 / 2 : ℝ≥0) : ℝ≥0∞) * f (val 2) +
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) * f (val 3) := by
  simp [tieLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

private theorem tieLaw_isProbabilityMeasure : IsProbabilityMeasure tieLaw := by
  constructor
  have h := tieLaw_integral (fun _ => 1)
  have hhalf : (1 / 2 + 1 / 2 : ℝ≥0) = 1 := by norm_num
  simpa only [lintegral_const, one_mul, mul_one, ← ENNReal.coe_add, hhalf, ENNReal.coe_one] using h

open scoped Classical in
-- Re-running the same two offers with seller-favored ties strictly improves actual revenue.
example : IsProbabilityMeasure tieLaw ∧ ∃ N : Menu (Fin 1),
    N.offers = {freeHalf, bundleOffer 1} ∧
    strictThreshold.expectedRevenue tieLaw = (((1 / 2 : ℝ≥0) : ℝ≥0∞) : EReal) ∧
    N.revenue tieLaw = 1 ∧
    N.toMeasurableSellingMechanism.expectedRevenue tieLaw = 1 ∧
    N.toMeasurableSellingMechanism.payment (val 2) = 1 ∧
    (N.toMeasurableSellingMechanism.alloc (val 2) 0 : ℝ) = 1 := by
  refine ⟨tieLaw_isProbabilityMeasure, ?_⟩
  obtain ⟨N, hN⟩ := exists_menu_with_offers {freeHalf, bundleOffer 1}
  have h2 := selects_full N hN 2 (Or.inl rfl)
  have h3 := selects_full N hN 3 (Or.inr rfl)
  have hrev : N.revenue tieLaw = 1 := by
    rw [Menu.revenue, tieLaw_integral, h2, h3]
    simp only [price, bundleOffer, ENNReal.coe_one, mul_one, ← ENNReal.coe_add]
    exact_mod_cast (by norm_num : (1 / 2 + 1 / 2 : ℝ≥0) = 1)
  refine ⟨N, hN, ?_, hrev, ?_, ?_, ?_⟩
  · rw [MeasurableSellingMechanism.expectedRevenue_eq_of_payment_nonneg _ _ (by
      intro v
      simp [strictThreshold, apply_ite (fun x : ℝ => 0 ≤ x)])]
    rw [MeasurableSellingMechanism.positiveRevenue, tieLaw_integral]
    norm_num [strictThreshold, val]
  · simp [N.toMeasurableSellingMechanism_expectedRevenue, hrev]
  · simp [h2, price, bundleOffer]
  · simp [N.toMeasurableSellingMechanism_alloc, h2, bundleOffer]

private def subsidy : MeasurableSellingMechanism (additiveValue (ι := Fin 1)) where
  alloc _ _ := ⟨0, le_rfl, zero_le_one⟩
  payment _ := -1
  measurable_alloc := measurable_const
  measurable_payment := measurable_const
  dsic _ _ := le_rfl
  ir v := by simp [additiveValue]

-- Subsidies are not silently converted into bids with clipped prices. The signed expected
-- payment is negative; a supported zero type can only pay zero in the replacement menu.
open scoped Classical in
example : subsidy.expectedRevenue (Measure.dirac 0) = -1 ∧
    ∃ N : Menu (Fin 1), N.offers.card ≤ 1 ∧
      subsidy.payment 0 < (price (N.select 0) : ℝ) ∧ N.revenue (Measure.dirac 0) = 0 := by
  constructor
  · norm_num [MeasurableSellingMechanism.expectedRevenue,
      MeasurableSellingMechanism.positiveRevenue, MeasurableSellingMechanism.negativeRevenue,
      subsidy, lintegral_dirac]
  · obtain ⟨N, hc, hpay⟩ := exists_menu_dominating_payment_on subsidy {0}
    have hnonneg : (0 : ℝ) ≤ (price (N.select 0) : ℝ) := NNReal.coe_nonneg _
    have hstrict : subsidy.payment 0 < (price (N.select 0) : ℝ) := by
      exact (show subsidy.payment 0 < 0 by norm_num [subsidy]).trans_le hnonneg
    refine ⟨N, by simpa using hc, hstrict, ?_⟩
    rw [Menu.revenue, lintegral_dirac]
    have h := N.isChoice 0
    cases hs : N.select 0 with
    | none => rfl
    | some e =>
      rw [hs] at h
      have hp := price_le_bundleValue_of_isChoice h
      have h0 : e.price = 0 := nonpos_iff_eq_zero.mp (by simpa [bundleValue] using hp)
      simp [price, h0]

private noncomputable def thresholdWithSubsidy :
    MeasurableSellingMechanism (additiveValue (ι := Fin 1)) where
  alloc := strictThreshold.alloc
  payment v := strictThreshold.payment v - 1 / 2
  measurable_alloc := strictThreshold.measurable_alloc
  measurable_payment := strictThreshold.measurable_payment.sub measurable_const
  dsic v r := by linarith [strictThreshold.dsic v r]
  ir v := by linarith [strictThreshold.ir v]

-- A mixed input has a genuinely subsidized supported report and a paid supported report.
-- The replacement must dominate both and still collect at least 1/2 at the paid report.
open scoped Classical in
example : thresholdWithSubsidy.payment (val 2) = -(1 / 2) ∧
    thresholdWithSubsidy.payment (val 3) = 1 / 2 ∧
    ∃ N : Menu (Fin 1), N.offers.card ≤ 2 ∧
      0 ≤ (price (N.select (val 2)) : ℝ) ∧ 1 / 2 ≤ (price (N.select (val 3)) : ℝ) := by
  have h2 : thresholdWithSubsidy.payment (val 2) = -(1 / 2) := by
    norm_num [thresholdWithSubsidy, strictThreshold, val]
  have h3 : thresholdWithSubsidy.payment (val 3) = 1 / 2 := by
    norm_num [thresholdWithSubsidy, strictThreshold, val]
  obtain ⟨N, hc, hp⟩ := exists_menu_dominating_payment_on thresholdWithSubsidy {val 2, val 3}
  refine ⟨h2, h3, N, hc.trans ((Finset.card_insert_le _ _).trans (by simp)),
    NNReal.coe_nonneg _, ?_⟩
  rw [← h3]
  exact hp _ (by simp)
