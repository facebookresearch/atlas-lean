/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PersonalizedReserveRegular
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Probability.ProductMeasure

/-! # Clients for reserve auctions under arbitrary regular laws

* The **equal-revenue law**, the law of `1 / U` for `U` uniform on `(0, 1]`, accepts the price
  `p ≥ 1` with probability `1 / p`. Its raw revenue curve equals `1` on `(0, 1]` and `0` at `0`;
  its mean is infinite. For two such bidders every eager auction has finite expected receipt, the
  reserve benchmarks are finite genuine suprema, and the factor-four bound applies to the eager
  auction itself.
* **Point masses** (atoms, no density) are regular, and the eager auction with reserves equal to
  the values extracts the highest value.
-/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.SingleParameter

namespace MathlibExtTest.GameTheory.MechanismDesign.PersonalizedReserveRegular

/-! ### The equal-revenue law -/

/-- The law of `1 / U`, `U` uniform on `(0, 1]`. -/
noncomputable def equalRevenue : Measure ℝ :=
  (volume.restrict (Ioc (0 : ℝ) 1)).map fun u => 1 / u

theorem measurable_one_div : Measurable fun u : ℝ => 1 / u := by
  simpa only [one_div] using measurable_inv

theorem equalRevenue_apply {s : Set ℝ} (hs : MeasurableSet s) :
    equalRevenue s = volume ((fun u : ℝ => 1 / u) ⁻¹' s ∩ Ioc 0 1) := by
  rw [equalRevenue, Measure.map_apply measurable_one_div hs,
    Measure.restrict_apply (measurable_one_div hs)]

instance : IsProbabilityMeasure equalRevenue :=
  ⟨by rw [equalRevenue_apply MeasurableSet.univ, preimage_univ, univ_inter]; simp⟩

theorem equalRevenue_Iio_zero : equalRevenue (Iio 0) = 0 := by
  rw [equalRevenue_apply measurableSet_Iio]
  have : (fun u : ℝ => 1 / u) ⁻¹' Iio 0 ∩ Ioc 0 1 = ∅ := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ioc, mem_empty_iff_false, iff_false,
      not_and]
    intro h _ hu
    exact absurd h (not_lt.mpr (by positivity))
  rw [this, measure_empty]

theorem acceptProb_equalRevenue (p : ℝ) :
    acceptProb equalRevenue p = if p ≤ 1 then 1 else 1 / p := by
  unfold acceptProb
  rw [measureReal_def, equalRevenue_apply measurableSet_Ici]
  split
  · next hp =>
    have : (fun u : ℝ => 1 / u) ⁻¹' Ici p ∩ Ioc 0 1 = Ioc 0 1 := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Ioc, and_iff_right_iff_imp]
      rintro ⟨hu0, hu1⟩
      exact hp.trans (by rw [le_div_iff₀ hu0]; linarith)
    rw [this]; simp
  · next hp =>
    push Not at hp
    have hp0 : 0 < p := by linarith
    have : (fun u : ℝ => 1 / u) ⁻¹' Ici p ∩ Ioc 0 1 = Ioc 0 (1 / p) := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Ioc]
      constructor
      · rintro ⟨h, hu0, _⟩
        refine ⟨hu0, ?_⟩
        rw [le_div_iff₀ hu0] at h
        rw [le_div_iff₀ hp0]; linarith
      · rintro ⟨hu0, hu⟩
        rw [le_div_iff₀ hp0] at hu
        refine ⟨by rw [le_div_iff₀ hu0]; linarith, hu0, ?_⟩
        nlinarith
    rw [this, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by rw [sub_zero]; exact (one_div_pos.mpr hp0).le)]
    ring

theorem quantilePrice_equalRevenue {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    quantilePrice equalRevenue q = 1 / q := by
  have hset : {v | q ≤ acceptProb equalRevenue v} = Iic (1 / q) := by
    ext v
    change q ≤ acceptProb equalRevenue v ↔ v ≤ 1 / q
    rw [acceptProb_equalRevenue]
    have h1q : 1 ≤ 1 / q := by rw [le_div_iff₀ hq0]; linarith
    split
    · next hv => exact ⟨fun _ => hv.trans h1q, fun _ => hq1⟩
    · next hv =>
      push Not at hv
      have hv0 : 0 < v := by linarith
      rw [le_div_iff₀ hv0, le_div_iff₀ hq0, mul_comm]
  rw [quantilePrice, hset, csSup_Iic]

-- The median-quantile revenue used in the tail bound is not the assigned value at zero.
example : revenueCurve equalRevenue 0 = 0 ∧ revenueCurve equalRevenue (1 / 2) = 1 := by
  constructor
  · simp [revenueCurve]
  · rw [revenueCurve, quantilePrice_equalRevenue (q := 1 / 2) (by norm_num) (by norm_num)]
    norm_num

/-- The equal-revenue law is regular: its raw revenue curve is `1` on `(0, 1]`. -/
theorem isRegular_equalRevenue : IsRegular equalRevenue := by
  refine (concaveOn_const (c := (1 : ℝ)) (convex_Ioc 0 1)).congr fun q hq => ?_
  rw [revenueCurve, quantilePrice_equalRevenue hq.1 hq.2]
  field_simp [hq.1.ne']

/-- The equal-revenue law has an infinite mean. -/
theorem lintegral_equalRevenue_eq_top : ∫⁻ v, ENNReal.ofReal v ∂equalRevenue = ⊤ := by
  rw [equalRevenue, lintegral_map ENNReal.measurable_ofReal measurable_one_div]
  by_contra h
  have hint : IntegrableOn (fun u : ℝ => 1 / u) (Ioc 0 1) := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      measurable_one_div.aestronglyMeasurable ?_).mp h
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact le_of_lt (by have := hu.1; positivity)
  have hii : IntervalIntegrable (fun u : ℝ => u⁻¹) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    simpa only [one_div] using hint
  rcases intervalIntegrable_inv_iff.mp hii with h01 | h01
  · norm_num at h01
  · exact h01 (by simp)

private noncomputable abbrev νER : Fin 2 → Measure ℝ := fun _ => equalRevenue

private lemma h0ER : ∀ i, νER i (Iio 0) = 0 := fun _ => equalRevenue_Iio_zero

private lemma hregER : ∀ i, IsRegular (νER i) := fun _ => isRegular_equalRevenue

/-- Two equal-revenue bidders (infinite means): both reserve benchmarks are genuine least upper
bounds of expected revenues, and the real anonymous-reserve benchmark is the extended one, which
is finite. -/
example : IsLUB (Set.range fun r : {r : Fin 2 → ℝ // 0 ≤ r} =>
      eagerReserveRevenue (Measure.pi νER) r) (personalizedReserveBenchmark (Measure.pi νER)) ∧
    ENNReal.ofReal (anonymousReserveBenchmark (Measure.pi νER)) =
      SingleItemPricing.anonymousReserveBenchmark νER ∧
    SingleItemPricing.anonymousReserveBenchmark νER < ⊤ :=
  ⟨isLUB_personalizedReserveBenchmark_of_isRegular νER h0ER hregER,
    ofReal_anonymousReserveBenchmark_eq_canonical_of_isRegular νER h0ER hregER,
    anonymousReserveBenchmark_lt_top_of_isRegular νER h0ER hregER⟩

/-- **Client.** The eager auction with reserves `(1, 3)` is in the general class, so its revenue
is at most four times the extended anonymous-reserve benchmark. -/
example : ENNReal.ofReal (eagerReserveRevenue (Measure.pi νER) ![1, 3]) ≤
    4 * SingleItemPricing.anonymousReserveBenchmark νER := by
  have hr : (0 : Fin 2 → ℝ) ≤ ![1, 3] := fun j => by fin_cases j <;> norm_num
  exact ofReal_integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular νER h0ER
    hregER
    (measurable_eagerReserve_alloc _) eagerReserve_alloc_mem_Icc sum_eagerReserve_alloc_le_one
    (integrable_eagerReserve_pay_of_isRegular νER h0ER hregER hr)
    (fun i b => eagerReserve_isIncentiveCompatibleOn _ hr i 0 b)
    (fun i => eagerReserve_truthfulUtility_nonneg _ hr i 0)

/-- The eager auction's payment slices are integrable at every legal report: a payment at report
`s ≥ 0` lies in `[0, s]`. -/
private theorem hasIntegrableReportSlices_eagerReserve (μ : Measure (Fin 2 → ℝ))
    [IsFiniteMeasure μ] {r : Fin 2 → ℝ} (hr : 0 ≤ r) :
    HasIntegrableReportSlices μ (eagerReserve 2 r).pay (fun _ => Ici 0) := by
  intro i s hs
  refine Integrable.of_bound
    ((measurable_eagerReserve_pay r i).comp measurable_update_left).aestronglyMeasurable s
    (ae_of_all _ fun t => ?_)
  have h := eagerReserve_pay_mem hr (Function.update t i s) i
  rw [Function.update_self, max_eq_left (show (0 : ℝ) ≤ s from hs)] at h
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

/-- **Faithful-reading client.** The same eager auction has integrable payment slices at every
report `s ≥ 0`, so the `…_of_slices` form applies with genuine interim expectations. -/
example : ENNReal.ofReal (eagerReserveRevenue (Measure.pi νER) ![1, 3]) ≤
    4 * SingleItemPricing.anonymousReserveBenchmark νER := by
  have hr : (0 : Fin 2 → ℝ) ≤ ![1, 3] := fun j => by fin_cases j <;> norm_num
  exact ofReal_integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular_of_slices νER
    h0ER hregER
    (measurable_eagerReserve_alloc _) eagerReserve_alloc_mem_Icc sum_eagerReserve_alloc_le_one
    (integrable_eagerReserve_pay_of_isRegular νER h0ER hregER hr)
    (hasIntegrableReportSlices_eagerReserve _ hr)
    (fun i b => eagerReserve_isIncentiveCompatibleOn _ hr i 0 b)
    (fun i => eagerReserve_truthfulUtility_nonneg _ hr i 0)

/-! ### The reserves `(1, 3)`: a lower bound above `1`, and infinite means

Both bidders have the classical Pareto law with scale `1` and index `1` (the equal-revenue law).
Bidder `0` clears `1` almost surely; bidder `1` clears `3` with probability `1/3`. -/

private lemma r13_nonneg : (0 : Fin 2 → ℝ) ≤ ![1, 3] := fun j => by fin_cases j <;> norm_num

private lemma fin2_cases (w : Fin 2) : w = 0 ∨ w = 1 := by fin_cases w <;> simp

/-- **Pointwise receipt.** At every profile whose first value is at least `1` (almost every
profile under the Pareto law), the eager auction with reserves `(1, 3)` collects at least `1`, and
at least `3` when moreover the first value is below `3` and the second is at least `3` (then bidder
`1` wins and pays at least its reserve). -/
theorem one_add_two_indicator_le_pay {t : Fin 2 → ℝ} (ht : 1 ≤ t 0) :
    1 + 2 * (Set.pi univ ![Iio (3 : ℝ), Ici 3]).indicator (fun _ => (1 : ℝ)) t ≤
      ∑ i, (eagerReserve 2 ![1, 3]).pay t i := by
  have hs : HasSurvivor ![1, 3] t := ⟨0, by simpa using ht⟩
  rw [revenue_eq, ite_eq_left hs]
  have hres := reserve_le_price (i := eagerWinner ![1, 3] t) ⟨hs, rfl⟩
  by_cases hE : t ∈ Set.pi univ ![Iio (3 : ℝ), Ici 3]
  · rw [indicator_of_mem hE]
    have h0 : t 0 < 3 := by simpa using hE 0 (mem_univ _)
    have h1 : 3 ≤ t 1 := by simpa using hE 1 (mem_univ _)
    have hw : eagerWinner ![1, 3] t = 1 := by
      have hmax := vickreyWinner_max (filteredBid ![1, 3] t) 1
      change filteredBid ![1, 3] t 1 ≤ filteredBid ![1, 3] t (eagerWinner ![1, 3] t) at hmax
      rcases fin2_cases (eagerWinner ![1, 3] t) with h | h
      · rw [h] at hmax
        have e0 : filteredBid ![1, 3] t 0 = t 0 := ite_eq_left (by simpa using ht)
        have e1 : filteredBid ![1, 3] t 1 = t 1 := ite_eq_left (by simpa using h1)
        rw [e0, e1] at hmax
        linarith
      · exact h
    rw [hw] at hres
    norm_num at hres
    linarith
  · rw [indicator_of_notMem hE]
    have : (1 : ℝ) ≤ ![1, 3] (eagerWinner ![1, 3] t) := by
      rcases fin2_cases (eagerWinner ![1, 3] t) with h | h <;> simp [h]
    linarith

/-- The first-value hypothesis matters: at the zero profile no bidder clears its reserve and the
receipt is `0`. -/
example : ∑ i, (eagerReserve 2 ![1, 3]).pay 0 i = 0 := by
  rw [revenue_eq]
  simp [HasSurvivor, Fin.exists_fin_two]

theorem equalRevenue_real_Ici_three : equalRevenue.real (Ici 3) = 1 / 3 := by
  have h := acceptProb_equalRevenue 3
  unfold acceptProb at h
  rw [h]; norm_num

/-- **A lower bound above `1`.** With two independent Pareto bidders (infinite means) the eager
auction with reserves `(1, 3)` earns at least `13/9`, strictly more than the `1` that bidder `0`
alone guarantees: at least `1` almost surely, and at least `3` on an event of probability
`(2/3)(1/3) = 2/9`. -/
theorem thirteen_ninths_le_eagerReserveRevenue :
    13 / 9 ≤ eagerReserveRevenue (Measure.pi νER) ![1, 3] := by
  set E : Set (Fin 2 → ℝ) := Set.pi univ ![Iio (3 : ℝ), Ici 3] with hEdef
  have hE : MeasurableSet E :=
    MeasurableSet.univ_pi fun i => by fin_cases i <;> simp [measurableSet_Iio, measurableSet_Ici]
  have hge : ∀ᵐ t ∂(Measure.pi νER), 1 ≤ t 0 := by
    have hm : MeasurableSet {t : Fin 2 → ℝ | 1 ≤ t 0} :=
      measurableSet_le measurable_const (measurable_pi_apply 0)
    have h1 : Measure.pi νER {t : Fin 2 → ℝ | 1 ≤ t 0} = 1 := by
      rw [measure_pi_le_eval νER 0 1]
      have h := acceptProb_equalRevenue 1
      unfold acceptProb at h
      rw [ite_eq_left (show (1 : ℝ) ≤ 1 from le_rfl), measureReal_def,
        ENNReal.toReal_eq_one_iff] at h
      exact h
    exact (mem_ae_iff).mpr ((prob_compl_eq_zero_iff hm).mpr h1)
  have hμE : (Measure.pi νER).real E = 2 / 9 := by
    have hc : Iio (3 : ℝ) = (Ici 3)ᶜ := by ext; simp
    have h3 : equalRevenue.real (Iio 3) = 2 / 3 := by
      rw [hc, measureReal_compl measurableSet_Ici, probReal_univ, equalRevenue_real_Ici_three]
      norm_num
    rw [hEdef, measureReal_def, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← measureReal_def, ← measureReal_def, h3, equalRevenue_real_Ici_three]
    norm_num
  have hint : Integrable (fun t : Fin 2 → ℝ => 1 + 2 * E.indicator (fun _ => (1 : ℝ)) t)
      (Measure.pi νER) :=
    (integrable_const 1).add ((integrable_indicator_iff hE).mpr (integrable_const 1).integrableOn
      |>.const_mul 2)
  have hmono := integral_mono_ae hint
    (integrable_sum_eagerReserve_pay_of_isRegular νER h0ER hregER r13_nonneg)
    (hge.mono fun t ht => one_add_two_indicator_le_pay ht)
  rw [integral_add (integrable_const 1) ((integrable_indicator_iff hE).mpr
      (integrable_const 1).integrableOn |>.const_mul 2), integral_const, integral_const_mul,
    integral_indicator_const (1 : ℝ) hE] at hmono
  · unfold eagerReserveRevenue
    simp only [probReal_univ, smul_eq_mul, mul_one] at hmono
    rw [hμE] at hmono
    linarith

/-- **The same draw: `i ≠ j` is needed.** Under the product law, the minimum of the first value
with itself is that value, whose mean is infinite; `lintegral_min_lt_top` needs distinct
coordinates. -/
theorem lintegral_min_self_eq_top :
    ∫⁻ t, ENNReal.ofReal (min (t 0) (t 0)) ∂(Measure.pi νER) = ⊤ := by
  simp only [min_self]
  rw [(measurePreserving_eval νER 0).lintegral_comp ENNReal.measurable_ofReal]
  exact lintegral_equalRevenue_eq_top

/-- Distinct coordinates: the minimum of the two independent values has a finite mean. -/
example : ∫⁻ t, ENNReal.ofReal (min (t 0) (t 1)) ∂(Measure.pi νER) < ⊤ :=
  lintegral_min_lt_top νER h0ER hregER (by decide)

/-- **Finite receipt, infinite welfare.** The highest value has an infinite mean, so the
finiteness of eager receipts (`lintegral_sum_eagerReserve_pay_le`) is not a consequence of
bounding the receipt by the welfare. -/
theorem lintegral_max_eq_top :
    ∫⁻ t, ENNReal.ofReal (max (t 0) (t 1)) ∂(Measure.pi νER) = ⊤ := by
  refine top_le_iff.mp ?_
  calc (⊤ : ENNReal) = ∫⁻ t, ENNReal.ofReal (t 0) ∂(Measure.pi νER) := by
        rw [(measurePreserving_eval νER 0).lintegral_comp ENNReal.measurable_ofReal]
        exact lintegral_equalRevenue_eq_top.symm
    _ ≤ _ := lintegral_mono fun t => ENNReal.ofReal_le_ofReal (le_max_left _ _)

/-! ### Point masses -/

theorem acceptProb_dirac (a p : ℝ) :
    acceptProb (Measure.dirac a) p = if p ≤ a then 1 else 0 := by
  unfold acceptProb
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
  by_cases h : p ≤ a <;> simp [h, Set.indicator]

theorem isRegular_dirac (a : ℝ) : IsRegular (Measure.dirac a) := by
  have hR : ∀ q ∈ Ioc (0 : ℝ) 1, revenueCurve (Measure.dirac a) q = a * q := by
    intro q hq
    have hset : {v | q ≤ acceptProb (Measure.dirac a) v} = Iic a := by
      ext v
      change q ≤ acceptProb (Measure.dirac a) v ↔ v ≤ a
      rw [acceptProb_dirac]
      by_cases h : v ≤ a
      · simp [h, hq.2]
      · simp only [h, iff_false, ite_false, not_le]; exact hq.1
    rw [revenueCurve, quantilePrice, hset, csSup_Iic, mul_comm]
  exact (LinearMap.concaveOn (LinearMap.mulLeft ℝ a) (convex_Ioc 0 1)).congr
    fun q hq => by rw [hR q hq]; rfl

/-- Point masses `1` and `2`: the eager auction with reserves equal to the values collects the
highest value `2`. -/
example : ∑ i, (eagerReserve 2 ![1, 2]).pay ![1, 2] i = 2 := by
  have hf : filteredBid (![1, 2] : Fin 2 → ℝ) ![1, 2] = ![1, 2] := by
    funext j; fin_cases j <;> norm_num [filteredBid]
  have hw : eagerWinner (![1, 2] : Fin 2 → ℝ) ![1, 2] = 1 := by
    rw [eagerWinner, hf]
    apply vickreyWinner_eq_of_forall_lt
    intro j hj; fin_cases j
    · norm_num
    · exact absurd rfl hj
  have hp : vickreyPrice (![1, 2] : Fin 2 → ℝ) ≤ 2 := by
    rw [← hf]
    have := price_le_bid (r := ![1, 2]) (b := ![1, 2]) (i := 1)
      (fun j => by fin_cases j <;> norm_num) ⟨⟨1, by norm_num⟩, hw⟩
    exact (le_max_right _ _).trans (by simpa [eagerPrice] using this)
  rw [revenue_eq, ite_eq_left ⟨1, by norm_num⟩, eagerPrice, hw, hf]
  simp only [Matrix.cons_val_one]
  exact max_eq_left hp

/-- The point-mass laws are regular, so the general results apply to them. -/
example : IsLUB (Set.range fun r : {r : Fin 2 → ℝ // 0 ≤ r} => eagerReserveRevenue
      (Measure.pi fun i : Fin 2 => Measure.dirac ((![1, 2] : Fin 2 → ℝ) i)) r)
    (personalizedReserveBenchmark
      (Measure.pi fun i : Fin 2 => Measure.dirac ((![1, 2] : Fin 2 → ℝ) i))) :=
  isLUB_personalizedReserveBenchmark_of_isRegular _
    (fun i => by fin_cases i <;> simp [Measure.dirac_apply'])
    (fun i => isRegular_dirac _)

/-- **Atomic client.** For point masses `(1, 2)`, the Vickrey auction without reserves (itself in
the class) earns at most the monopoly-reserve eager auction, which earns the highest value `2`. -/
example :
    eagerReserveRevenue (Measure.pi fun j : Fin 2 => Measure.dirac ((![1, 2] : Fin 2 → ℝ) j)) 0 ≤
      eagerReserveRevenue (Measure.pi fun j : Fin 2 => Measure.dirac ((![1, 2] : Fin 2 → ℝ) j))
        ![1, 2] ∧
    eagerReserveRevenue (Measure.pi fun j : Fin 2 => Measure.dirac ((![1, 2] : Fin 2 → ℝ) j))
      ![1, 2] = 2 := by
  have hv : (0 : Fin 2 → ℝ) ≤ ![1, 2] := fun j => by fin_cases j <;> norm_num
  refine ⟨integral_sum_payment_le_eagerReserveRevenue_dirac hv eagerReserve_alloc_mem_Icc
    sum_eagerReserve_alloc_le_one (fun i b => eagerReserve_isIncentiveCompatibleOn _ le_rfl i 0 b)
    (fun i => eagerReserve_truthfulUtility_nonneg _ le_rfl i 0), ?_⟩
  have hw : vickreyWinner (![1, 2] : Fin 2 → ℝ) = 1 := by
    apply vickreyWinner_eq_of_forall_lt
    intro j hj; fin_cases j
    · norm_num
    · exact absurd rfl hj
  unfold eagerReserveRevenue
  rw [← Measure.infinitePi_eq_pi, Measure.infinitePi_dirac, integral_dirac,
    sum_eagerReserve_pay_self hv, hw]
  rfl

/-! ### Axiom guards -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.lintegral_min_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.lintegral_min_lt_top

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.lintegral_sum_eagerReserve_pay_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.lintegral_sum_eagerReserve_pay_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.integrable_sum_eagerReserve_pay_of_isRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.integrable_sum_eagerReserve_pay_of_isRegular

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.isLUB_anonymousReserveBenchmark_of_isRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.isLUB_anonymousReserveBenchmark_of_isRegular

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.isLUB_personalizedReserveBenchmark_of_isRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.isLUB_personalizedReserveBenchmark_of_isRegular

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.ofReal_anonymousReserveBenchmark_eq_canonical_of_isRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.ofReal_anonymousReserveBenchmark_eq_canonical_of_isRegular

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.anonymousReserveBenchmark_lt_top_of_isRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SingleItemPricing.anonymousReserveBenchmark_lt_top_of_isRegular

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.ofReal_integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SingleItemPricing.ofReal_integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.ofReal_integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular_of_slices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SingleItemPricing.ofReal_integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular_of_slices

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular_of_slices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sum_payment_le_four_mul_anonymousReserveBenchmark_of_isRegular_of_slices

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.exists_anonymousReserve_four_mul_add_of_isRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.exists_anonymousReserve_four_mul_add_of_isRegular

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.exists_anonymousReserve_four_mul_add_of_isRegular_of_slices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.exists_anonymousReserve_four_mul_add_of_isRegular_of_slices

/--
info: 'MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve.integral_sum_payment_le_eagerReserveRevenue_dirac' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PersonalizedReserve.integral_sum_payment_le_eagerReserveRevenue_dirac

end MathlibExtTest.GameTheory.MechanismDesign.PersonalizedReserveRegular
