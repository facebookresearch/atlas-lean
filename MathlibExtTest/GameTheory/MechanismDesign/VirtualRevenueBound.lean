/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.VirtualRevenueBound
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tests for the single-agent virtual-revenue bound.

**Equal-revenue law.** The value `1 / U` with `U` uniform on `(0, 1]` accepts a price `c` with
probability `1` for `c ≤ 1`, zero and negative prices included, and `1 / c` for `c ≥ 1`
(`acceptProb_pareto_of_le`, `acceptProb_pareto`); it has no finite mean, and the flat revenue curve
`R ≡ 1` on `(0, 1]`, so `R' = 0` and `r₀ = 1`. The posted price `2` earns exactly `1`. The bound
gives `1 ≤ r₀ · X₀ + 0 = 1`, tight, while the derivative term alone is `0 < 1`: the endpoint term
`r₀ X₀` cannot be dropped. -/

open Set MeasureTheory Filter Topology
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (rightSlope)

namespace MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound

noncomputable abbrev unif : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

instance : IsProbabilityMeasure unif := ⟨by
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]; simp⟩

/-- The equal-revenue law: the value `1 / U`. -/
noncomputable def pareto : Measure ℝ := unif.map fun u => 1 / u

theorem measurable_inv' : Measurable fun u : ℝ => 1 / u := by
  simpa only [one_div] using measurable_inv

instance : IsProbabilityMeasure pareto := by unfold pareto; infer_instance

theorem pareto_apply {s : Set ℝ} (hs : MeasurableSet s) :
    pareto s = volume ((fun u : ℝ => 1 / u) ⁻¹' s ∩ Ioc 0 1) := by
  rw [pareto, Measure.map_apply measurable_inv' hs, Measure.restrict_apply' measurableSet_Ioc]

theorem pareto_Iio_zero : pareto (Iio 0) = 0 := by
  rw [pareto_apply measurableSet_Iio]
  have : (fun u : ℝ => 1 / u) ⁻¹' Iio 0 ∩ Ioc 0 1 = ∅ := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ioc, mem_empty_iff_false, iff_false,
      not_and]
    intro h hu _
    have : 0 < 1 / u := by positivity
    linarith
  rw [this, measure_empty]

theorem acceptProb_pareto {c : ℝ} (hc : 1 ≤ c) : acceptProb pareto c = 1 / c := by
  have hset : (fun u : ℝ => 1 / u) ⁻¹' Ici c ∩ Ioc 0 1 = Ioc 0 (1 / c) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Ioc]
    constructor
    · rintro ⟨h, hu0, _⟩
      refine ⟨hu0, ?_⟩
      rw [le_div_iff₀ hu0] at h
      rw [le_div_iff₀ (by linarith)]
      linarith
    · rintro ⟨hu0, hu⟩
      have hc0 : 0 < c := by linarith
      rw [le_div_iff₀ hc0] at hu
      refine ⟨by rw [le_div_iff₀ hu0]; linarith, hu0, ?_⟩
      nlinarith
  have hc0 : 0 < 1 / c := one_div_pos.2 (by linarith)
  rw [acceptProb, measureReal_def, pareto_apply measurableSet_Ici, hset, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal hc0.le]

theorem acceptProb_pareto_of_le {c : ℝ} (hc : c ≤ 1) : acceptProb pareto c = 1 := by
  have h1 := acceptProb_pareto (le_refl (1 : ℝ))
  have hle : acceptProb pareto 1 ≤ acceptProb pareto c := acceptProb_antitone hc
  have := acceptProb_le_one (μ := pareto) c
  rw [h1] at hle
  linarith

theorem quantilePrice_pareto {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    quantilePrice pareto q = 1 / q := by
  have hset : {v | q ≤ acceptProb pareto v} = Iic (1 / q) := by
    ext v
    simp only [mem_ofPred_eq, mem_Iic]
    rcases le_or_gt v 1 with hv | hv
    · rw [acceptProb_pareto_of_le hv]
      have : 1 ≤ 1 / q := by rw [le_div_iff₀ hq.1]; linarith [hq.2]
      constructor
      · intro _; linarith
      · intro _; exact hq.2
    · rw [acceptProb_pareto hv.le, le_div_iff₀ (by linarith : (0 : ℝ) < v), le_div_iff₀ hq.1,
        mul_comm]
  rw [quantilePrice, hset, csSup_Iic]


/-- The equal-revenue curve is flat. -/
theorem revenueCurve_pareto {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) : revenueCurve pareto q = 1 := by
  rw [revenueCurve, quantilePrice_pareto hq, mul_one_div_cancel hq.1.ne']

theorem isRegular_pareto : IsRegular pareto := by
  refine ⟨convex_Ioc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hz : a • x + b • y ∈ Ioc (0 : ℝ) 1 := convex_Ioc 0 1 hx hy ha hb hab
  rw [revenueCurve_pareto hx, revenueCurve_pareto hy, revenueCurve_pareto hz, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, hab]

theorem rightSlope_pareto {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    rightSlope (revenueCurve pareto) q = 0 := by
  have hev : revenueCurve pareto =ᶠ[𝓝[Ioi q] q] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhdsGT hq.2] with x hx
    exact revenueCurve_pareto ⟨hq.1.trans hx.1, hx.2.le⟩
  have hd : HasDerivWithinAt (revenueCurve pareto) 0 (Ioi q) q :=
    (hasDerivWithinAt_const q (Ioi q) (1 : ℝ)).congr_of_eventuallyEq hev
      (revenueCurve_pareto ⟨hq.1, hq.2.le⟩)
  exact hd.derivWithin (uniqueDiffWithinAt_Ioi q)

theorem rightSlope_pareto_ae :
    ∀ᵐ q ∂unif, rightSlope (revenueCurve pareto) q = 0 := by
  have h1 : volume ({1} : Set ℝ) = 0 := measure_singleton 1
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with q hq1 hq
  exact rightSlope_pareto ⟨hq.1, lt_of_le_of_ne hq.2 hq1⟩

/-- `r₀ = 1`, the flat value. -/
theorem limitAtZero_pareto : limitAtZero (revenueCurve pareto) = 1 := by
  have hint : ∫ q in (0 : ℝ)..(1 / 2), rightSlope (revenueCurve pareto) q = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine integral_eq_zero_of_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    have h1 : volume ({1 / 2} : Set ℝ) = 0 := measure_singleton _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with q hq1 hq
    exact rightSlope_pareto ⟨hq.1, by linarith [lt_of_le_of_ne hq.2 hq1]⟩
  rw [limitAtZero, hint, sub_zero, revenueCurve_pareto ⟨by norm_num, by norm_num⟩]

/-- The equal-revenue law has no finite mean. -/
theorem not_integrable_id_pareto : ¬ Integrable (fun t : ℝ => t) pareto := by
  intro h
  change Integrable id _ at h
  rw [pareto, integrable_map_measure aestronglyMeasurable_id measurable_inv'.aemeasurable] at h
  have h' : IntegrableOn (fun u : ℝ => u⁻¹) (Ioc 0 1) := by
    have h2 : Integrable (fun u : ℝ => u⁻¹) unif := by simpa [Function.comp, one_div] using h
    exact h2
  have hii : IntervalIntegrable (fun u : ℝ => u⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 h'
  rcases intervalIntegrable_inv_iff.1 hii with h0 | h0
  · norm_num at h0
  · exact h0 (by simp)

/-! The posted price `2`. -/

noncomputable def Q2 (t : ℝ) : ℝ := if 2 ≤ t then 1 else 0
noncomputable def P2 (t : ℝ) : ℝ := if 2 ≤ t then 2 else 0

theorem hIC2 : ∀ b, IsIncentiveCompatibleOn Q2 P2 0 b := fun b s _ t _ => by
  simp only [truthfulUtility, Q2, P2]
  split_ifs <;> linarith

theorem hQ2 : ∀ t, 0 ≤ t → Q2 t ∈ Icc (0 : ℝ) 1 := fun t _ => by
  unfold Q2; split_ifs <;> norm_num

theorem hU2 : 0 ≤ truthfulUtility Q2 P2 0 := by simp [truthfulUtility, Q2, P2]; norm_num

theorem measurable_P2 : Measurable P2 :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem hP2 : Integrable P2 pareto :=
  Integrable.of_bound measurable_P2.aestronglyMeasurable 2 (ae_of_all _ fun t => by
    unfold P2; split_ifs <;> norm_num)

/-- The posted price `2` earns exactly `1`. -/
theorem revenue_P2 : ∫ t, P2 t ∂pareto = 1 := by
  have : P2 = (Ici (2 : ℝ)).indicator fun _ => 2 := by
    funext t; simp [P2, Set.indicator, mem_Ici]
  rw [this, integral_indicator_const _ measurableSet_Ici, smul_eq_mul]
  have h := acceptProb_pareto (show (1 : ℝ) ≤ 2 by norm_num)
  rw [acceptProb] at h
  rw [h]; norm_num

/-- All levels below `1` are sold with positive probability, so `X₀ = 1`. -/
theorem topAlloc_P2 : topAlloc pareto Q2 = 1 := by
  have hlev : ∀ u ∈ Ioo (0 : ℝ) 1, levelProb pareto Q2 u = 1 / 2 := by
    intro u hu
    have hmax : ∀ t : ℝ, 2 ≤ max t 0 ↔ 2 ≤ t := fun t => by
      constructor
      · intro h
        rcases le_total t 0 with ht | ht
        · rw [max_eq_right ht] at h; linarith
        · rwa [max_eq_left ht] at h
      · intro h; exact h.trans (le_max_left _ _)
    have hset : {t : ℝ | u < Q2 (max t 0)} = Ici 2 := by
      ext t
      simp only [mem_ofPred_eq, mem_Ici, Q2]
      split_ifs with h
      · exact ⟨fun _ => (hmax t).1 h, fun _ => hu.2⟩
      · constructor
        · intro hlt; linarith [hu.1]
        · intro h2; exact absurd ((hmax t).2 h2) h
    rw [levelProb, hset]
    have h := acceptProb_pareto (show (1 : ℝ) ≤ 2 by norm_num)
    rw [acceptProb] at h
    exact h
  have hset : {u | 0 < levelProb pareto Q2 u} ∩ Ioc 0 1 = Ioo 0 1 := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨h, hu0, hu1⟩
      refine ⟨hu0, lt_of_le_of_ne hu1 fun h1 => ?_⟩
      subst h1
      have hempty : {t : ℝ | (1 : ℝ) < Q2 (max t 0)} = ∅ := by
        ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, Q2]
        split_ifs <;> norm_num
      rw [levelProb, hempty, measureReal_empty] at h
      exact lt_irrefl _ h
    · rintro ⟨hu0, hu1⟩
      exact ⟨by rw [hlev u ⟨hu0, hu1⟩]; norm_num, hu0, hu1.le⟩
  rw [topAlloc, measureReal_restrict_apply' measurableSet_Ioc, hset,
    Real.volume_real_Ioo_of_le zero_le_one, sub_zero]

/-- The derivative term vanishes. -/
theorem derivTerm_P2 :
    ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve pareto) q * quantileAlloc pareto Q2 q = 0 :=
  integral_eq_zero_of_ae (by
    filter_upwards [rightSlope_pareto_ae] with q hq
    rw [hq, zero_mul]; rfl)

/-- **The bound is tight and the endpoint term is essential.** -/
example : ∫ t, P2 t ∂pareto ≤ limitAtZero (revenueCurve pareto) * topAlloc pareto Q2 +
    ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve pareto) q * quantileAlloc pareto Q2 q ∧
    limitAtZero (revenueCurve pareto) * topAlloc pareto Q2 +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve pareto) q * quantileAlloc pareto Q2 q = 1 ∧
    ¬ (∫ t, P2 t ∂pareto ≤
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve pareto) q * quantileAlloc pareto Q2 q) := by
  refine ⟨integral_payment_le_virtualRevenue pareto_Iio_zero isRegular_pareto hIC2 hQ2 hU2 hP2,
    ?_, ?_⟩
  · rw [limitAtZero_pareto, topAlloc_P2, derivTerm_P2]; norm_num
  · rw [revenue_P2, derivTerm_P2]; norm_num

/-! ### A top atom

Half the mass is uniform on `(0, 1]` and half is an atom at the top value `1`. Then
`acceptProb c = 1 - c / 2` on `(0, 1]`, the price of quantile `q` is `1` for `q ≤ 1/2` (the atom)
and `2 (1 - q)` above, and the curve is `R q = min q (2 q (1 - q))`: regular, with `r₀ = 0`.
Posting the price `1` sells exactly to the atom, by acceptance at equality, and earns `1/2`.
The corollary bound evaluates to `r₀ · 1 + ∫_0^{1/2} R' = R (1/2) = 1/2`: tight. -/

noncomputable def topAtom : Measure ℝ :=
  (2⁻¹ : ENNReal) • unif + (2⁻¹ : ENNReal) • Measure.dirac 1

instance : IsProbabilityMeasure topAtom := ⟨by
  rw [topAtom, add_apply, smul_apply, smul_apply, measure_univ, measure_univ]
  simp only [smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two⟩

theorem topAtom_real {s : Set ℝ} (hs : MeasurableSet s) :
    topAtom.real s = 2⁻¹ * volume.real (s ∩ Ioc 0 1) + 2⁻¹ * (s.indicator 1 (1 : ℝ)) := by
  have hfin : volume (s ∩ Ioc (0 : ℝ) 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)
  have hind : s.indicator (1 : ℝ → ENNReal) 1 ≠ ⊤ := by
    by_cases h : (1 : ℝ) ∈ s <;> simp [Set.indicator, h]
  rw [measureReal_def, topAtom, add_apply, smul_apply, smul_apply,
    Measure.restrict_apply hs, Measure.dirac_apply' _ hs, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) hfin) (ENNReal.mul_ne_top (by simp) hind),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, measureReal_def]
  congr 2
  by_cases h : (1 : ℝ) ∈ s <;> simp [Set.indicator, h]

theorem topAtom_Iio_zero : topAtom (Iio 0) = 0 := by
  rw [topAtom, add_apply, smul_apply, smul_apply,
    Measure.restrict_apply measurableSet_Iio, Measure.dirac_apply' _ measurableSet_Iio]
  have : Iio (0 : ℝ) ∩ Ioc 0 1 = ∅ := by
    ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2; linarith
  simp [this, Set.indicator]

theorem acceptProb_topAtom {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    acceptProb topAtom c = 1 - c / 2 := by
  rw [acceptProb, topAtom_real measurableSet_Ici]
  have hset : Ici c ∩ Ioc (0 : ℝ) 1 = Ioc (max c 0) 1 ∪ ({c} ∩ Ioc 0 1) := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_union, mem_singleton_iff, max_lt_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases eq_or_lt_of_le h1 with h | h
      · exact Or.inr ⟨h.symm, h2, h3⟩
      · exact Or.inl ⟨⟨h, h2⟩, h3⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1.le, h2, h3⟩
      · exact ⟨h1.ge, h2, h3⟩
  have hvol : volume.real (Ici c ∩ Ioc (0 : ℝ) 1) = 1 - c := by
    have hsub : Ici c ∩ Ioc (0 : ℝ) 1 ⊆ Icc c 1 := fun x hx => ⟨hx.1, hx.2.2⟩
    have hsup : Ioc c 1 ⊆ Ici c ∩ Ioc (0 : ℝ) 1 := fun x hx =>
      ⟨hx.1.le, lt_of_le_of_lt hc.1 hx.1, hx.2⟩
    have h1 := measureReal_mono hsub (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have h2 := measureReal_mono hsup (ne_top_of_le_ne_top
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_right))
    rw [Real.volume_real_Icc_of_le hc.2] at h1
    rw [Real.volume_real_Ioc_of_le hc.2] at h2
    linarith
  rw [hvol]
  have : (1 : ℝ) ∈ Ici c := hc.2
  simp only [Set.indicator, this, ↓reduceIte, Pi.one_apply]
  ring

theorem acceptProb_topAtom_of_lt {c : ℝ} (hc : 1 < c) : acceptProb topAtom c = 0 := by
  rw [acceptProb, topAtom_real measurableSet_Ici]
  have : Ici c ∩ Ioc (0 : ℝ) 1 = ∅ := by
    ext x; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
    intro h1 _ h3; linarith
  have h1 : (1 : ℝ) ∉ Ici c := fun h => by simp only [mem_Ici] at h; linarith
  simp [this, Set.indicator, h1]

theorem quantilePrice_topAtom_low {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) (1 / 2)) :
    quantilePrice topAtom q = 1 := by
  have hset : {v | q ≤ acceptProb topAtom v} = Iic 1 := by
    ext v
    simp only [mem_ofPred_eq, mem_Iic]
    constructor
    · intro h
      by_contra hv
      rw [acceptProb_topAtom_of_lt (lt_of_not_ge hv)] at h
      linarith [hq.1]
    · intro hv
      have : acceptProb topAtom 1 ≤ acceptProb topAtom v := acceptProb_antitone hv
      rw [acceptProb_topAtom ⟨zero_le_one, le_rfl⟩] at this
      linarith [hq.2]
  rw [quantilePrice, hset, csSup_Iic]

theorem quantilePrice_topAtom_high {q : ℝ} (hq : q ∈ Icc (1 / 2 : ℝ) 1) :
    quantilePrice topAtom q = 2 * (1 - q) := by
  have hset : {v | q ≤ acceptProb topAtom v} = Iic (2 * (1 - q)) := by
    ext v
    simp only [mem_ofPred_eq, mem_Iic]
    constructor
    · intro h
      by_contra hv
      push Not at hv
      rcases le_or_gt v 1 with hv1 | hv1
      · rw [acceptProb_topAtom ⟨by linarith [hq.2], hv1⟩] at h; linarith
      · rw [acceptProb_topAtom_of_lt hv1] at h; linarith [hq.1]
    · intro hv
      have h0 : (0 : ℝ) ≤ 2 * (1 - q) := by linarith [hq.2]
      have h1 : 2 * (1 - q) ≤ 1 := by linarith [hq.1]
      have : acceptProb topAtom (2 * (1 - q)) ≤ acceptProb topAtom v := acceptProb_antitone hv
      rw [acceptProb_topAtom ⟨h0, h1⟩] at this
      linarith
  rw [quantilePrice, hset, csSup_Iic]

theorem revenueCurve_topAtom {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    revenueCurve topAtom q = min q (2 * q * (1 - q)) := by
  rcases le_or_gt q (1 / 2) with h | h
  · rw [revenueCurve, quantilePrice_topAtom_low ⟨hq.1, h⟩, mul_one,
      min_eq_left (by nlinarith [hq.1])]
  · rw [revenueCurve, quantilePrice_topAtom_high ⟨h.le, hq.2⟩,
      min_eq_right (by nlinarith [hq.1])]
    ring

theorem isRegular_topAtom : IsRegular topAtom := by
  have hlin : ConcaveOn ℝ (Ioc (0 : ℝ) 1) fun q => q := concaveOn_id (convex_Ioc 0 1)
  have hquad : ConcaveOn ℝ (Ioc (0 : ℝ) 1) fun q : ℝ => 2 * q * (1 - q) := by
    refine ⟨convex_Ioc 0 1, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  exact (hlin.inf hquad).congr fun q hq => (revenueCurve_topAtom hq).symm

theorem limitAtZero_topAtom : limitAtZero (revenueCurve topAtom) = 0 := by
  have hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ revenueCurve topAtom x := fun x hx => by
    rw [revenueCurve_topAtom hx]; exact le_min hx.1.le (by nlinarith [hx.1, hx.2])
  have h1 := tendsto_limitAtZero isRegular_topAtom hnn
  have h2 : Tendsto (revenueCurve topAtom) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id
    refine hid.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with q hq
    rw [revenueCurve_topAtom ⟨hq.1, by linarith [hq.2]⟩, min_eq_left (by nlinarith [hq.1, hq.2])]
  exact tendsto_nhds_unique h1 h2

noncomputable def Q1 (t : ℝ) : ℝ := if 1 ≤ t then 1 else 0

theorem hIC1 : ∀ b, IsIncentiveCompatibleOn Q1 Q1 0 b := fun b s _ t _ => by
  simp only [truthfulUtility, Q1]
  split_ifs <;> linarith

theorem hQ1 : ∀ t, 0 ≤ t → Q1 t ∈ Icc (0 : ℝ) 1 := fun t _ => by
  unfold Q1; split_ifs <;> norm_num

theorem hU1 : 0 ≤ truthfulUtility Q1 Q1 0 := by simp [truthfulUtility, Q1]; norm_num

theorem hP1 : Integrable Q1 topAtom :=
  Integrable.of_bound (Measurable.ite measurableSet_Ici measurable_const
    measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun t => by
      unfold Q1; split_ifs <;> norm_num)

/-- Posting `1` sells to the atom and earns `1/2`. -/
theorem revenue_Q1 : ∫ t, Q1 t ∂topAtom = 1 / 2 := by
  have : Q1 = (Ici (1 : ℝ)).indicator fun _ => 1 := by
    funext t; simp [Q1, Set.indicator, mem_Ici]
  rw [this, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one]
  have h := acceptProb_topAtom (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  rw [acceptProb] at h
  rw [h]; norm_num

/-- The corollary on the top atom, and its value `1/2`: tight. -/
example : ∫ t, Q1 t ∂topAtom ≤ limitAtZero (revenueCurve topAtom) * 1 +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve topAtom) q * Q1 (quantilePrice topAtom q) ∧
    limitAtZero (revenueCurve topAtom) * 1 +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve topAtom) q * Q1 (quantilePrice topAtom q) =
        1 / 2 := by
  refine ⟨integral_payment_le_virtualRevenue_of_le topAtom_Iio_zero isRegular_topAtom hIC1 hQ1
    hU1 hP1 (fun t _ => by unfold Q1; split_ifs <;> norm_num), ?_⟩
  have hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ revenueCurve topAtom x := fun x hx => by
    rw [revenueCurve_topAtom hx]; exact le_min hx.1.le (by nlinarith [hx.1, hx.2])
  have hae : ∀ᵐ q ∂unif, rightSlope (revenueCurve topAtom) q * Q1 (quantilePrice topAtom q) =
      if q < 1 / 2 then rightSlope (revenueCurve topAtom) q else 0 := by
    have h1 : volume ({1 / 2} : Set ℝ) = 0 := measure_singleton _
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with q hq12 hq
    rcases lt_or_gt_of_ne (show q ≠ 1 / 2 from hq12) with h | h
    · rw [quantilePrice_topAtom_low ⟨hq.1, h.le⟩]
      have h' : q < 2⁻¹ := by norm_num; linarith
      simp [Q1, h']
    · rw [quantilePrice_topAtom_high ⟨h.le, hq.2⟩]
      have : ¬ (1 ≤ 2 * (1 - q)) := by linarith
      have h' : ¬ q < 2⁻¹ := by norm_num; linarith
      simp [Q1, this, h']
  rw [integral_congr_ae hae, ← integral_rightSlope_eq_setIntegral ⟨by norm_num, by norm_num⟩,
    limitAtZero_topAtom, zero_mul, zero_add]
  have := eq_limitAtZero_add_integral isRegular_topAtom hnn (s := 1 / 2) (by norm_num)
    (by norm_num)
  rw [limitAtZero_topAtom, zero_add, revenueCurve_topAtom ⟨by norm_num, by norm_num⟩] at this
  rw [← this]; norm_num

/-! ### Boundaries of the definitions

`limitAtZero` is a defined number, and for a curve that is not concave it need not be the limit
at `0+`; at `q = 1` the integral representation of a general concave curve is an inequality,
which can be strict;
`mul_le_revenueCurve` bounds `c q`, not the posted-price revenue; and `topAlloc_le` uses `0 ≤ M`. -/

/-- A curve equal to `1` on `(-∞, 1/4)` and `0` from `1/4` on. -/
noncomputable def jumpCurve (q : ℝ) : ℝ := if q < 1 / 4 then 1 else 0

theorem jumpCurve_of_lt {x : ℝ} (h : x < 1 / 4) : jumpCurve x = 1 := by
  unfold jumpCurve; split_ifs with hc
  · rfl
  · exact absurd h hc

theorem jumpCurve_of_ge {x : ℝ} (h : 1 / 4 ≤ x) : jumpCurve x = 0 := by
  unfold jumpCurve; split_ifs with hc
  · exact absurd hc (not_lt.2 h)
  · rfl

theorem rightSlope_jumpCurve (q : ℝ) : rightSlope jumpCurve q = 0 := by
  rcases lt_or_ge q (1 / 4) with h | h
  · have hev : jumpCurve =ᶠ[𝓝[Ioi q] q] fun _ => 1 := by
      filter_upwards [Ioo_mem_nhdsGT h] with x hx
      exact jumpCurve_of_lt hx.2
    exact ((hasDerivWithinAt_const q (Ioi q) (1 : ℝ)).congr_of_eventuallyEq hev
      (jumpCurve_of_lt h)).derivWithin (uniqueDiffWithinAt_Ioi q)
  · have hev : jumpCurve =ᶠ[𝓝[Ioi q] q] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact jumpCurve_of_ge (h.trans (le_of_lt hx))
    exact ((hasDerivWithinAt_const q (Ioi q) (0 : ℝ)).congr_of_eventuallyEq hev
      (jumpCurve_of_ge h)).derivWithin (uniqueDiffWithinAt_Ioi q)

/-- **`limitAtZero` is not the limit at `0+` without concavity.** The jump curve tends to `1` at
`0+`, its right slope is `0`, so its `limitAtZero` is `0`; it is not concave on `(0, 1]`. -/
example : Tendsto jumpCurve (𝓝[>] 0) (𝓝 1) ∧ limitAtZero jumpCurve = 0 ∧
    ¬ ConcaveOn ℝ (Ioc (0 : ℝ) 1) jumpCurve := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with q hq
    exact (jumpCurve_of_lt hq.2).symm
  · have hs : rightSlope jumpCurve = fun _ => 0 := funext rightSlope_jumpCurve
    rw [limitAtZero, hs]
    norm_num [jumpCurve]
  · have := h.2 (show (1 / 8 : ℝ) ∈ Ioc 0 1 from ⟨by norm_num, by norm_num⟩)
      (show (1 / 2 : ℝ) ∈ Ioc 0 1 from ⟨by norm_num, by norm_num⟩)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    norm_num [jumpCurve, smul_eq_mul] at this

/-- A curve equal to `1` below `1` and `0` from `1` on: concave and nonnegative on `(0, 1]`, with
a drop at the right endpoint. -/
noncomputable def dropCurve (q : ℝ) : ℝ := if q < 1 then 1 else 0

theorem concaveOn_dropCurve : ConcaveOn ℝ (Ioc (0 : ℝ) 1) dropCurve := by
  refine ⟨convex_Ioc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hle : ∀ w, dropCurve w ≤ 1 := fun w => by unfold dropCurve; split_ifs <;> norm_num
  have hnn : ∀ w, 0 ≤ dropCurve w := fun w => by unfold dropCurve; split_ifs <;> norm_num
  by_cases hz : a * x + b * y < 1
  · rw [show dropCurve (a * x + b * y) = 1 by simp [dropCurve, hz]]
    nlinarith [hle x, hle y]
  · push Not at hz
    have hxa : a * dropCurve x = 0 := by
      rcases ha.eq_or_lt with h | h
      · rw [← h, zero_mul]
      · have hx1 : x = 1 := by
          by_contra hne
          have hx' : x < 1 := lt_of_le_of_ne hx.2 hne
          nlinarith [mul_lt_mul_of_pos_left hx' h, mul_le_mul_of_nonneg_left hy.2 hb]
        simp [dropCurve, hx1]
    have hyb : b * dropCurve y = 0 := by
      rcases hb.eq_or_lt with h | h
      · rw [← h, zero_mul]
      · have hy1 : y = 1 := by
          by_contra hne
          have hy' : y < 1 := lt_of_le_of_ne hy.2 hne
          nlinarith [mul_lt_mul_of_pos_left hy' h, mul_le_mul_of_nonneg_left hx.2 ha]
        simp [dropCurve, hy1]
    rw [hxa, hyb, zero_add]
    exact hnn _

theorem rightSlope_dropCurve {q : ℝ} (hq : q < 1) : rightSlope dropCurve q = 0 := by
  have hev : dropCurve =ᶠ[𝓝[Ioi q] q] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhdsGT hq] with x hx
    simp [dropCurve, hx.2]
  exact ((hasDerivWithinAt_const q (Ioi q) (1 : ℝ)).congr_of_eventuallyEq hev
    (by simp [dropCurve, hq])).derivWithin (uniqueDiffWithinAt_Ioi q)

/-- **For a general concave curve the right-endpoint inequality can be strict.** For the drop
curve, a concave nonnegative function on `(0, 1]` given by a formula,
`le_limitAtZero_add_integral_one` gives `g 1 ≤ limitAtZero g + ∫_0^1 rightSlope g`, and the two
sides are `0` and `1`. -/
example : dropCurve 1 ≤ limitAtZero dropCurve + ∫ q in (0 : ℝ)..1, rightSlope dropCurve q ∧
    dropCurve 1 = 0 ∧ limitAtZero dropCurve + ∫ q in (0 : ℝ)..1, rightSlope dropCurve q = 1 := by
  have hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ dropCurve x := fun x _ => by
    unfold dropCurve; split_ifs <;> norm_num
  have hzero : ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∫ q in (0 : ℝ)..b, rightSlope dropCurve q = 0 := by
    intro b hb0 hb1
    have h : ∫ q in (0 : ℝ)..b, rightSlope dropCurve q = ∫ q in (0 : ℝ)..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (1 : ℝ))] with q hq1 hq
      rw [uIoc_of_le hb0] at hq
      exact rightSlope_dropCurve (lt_of_le_of_ne (hq.2.trans hb1) hq1)
    rw [h]; simp
  have hlim : limitAtZero dropCurve = 1 := by
    rw [limitAtZero, hzero (1 / 2) (by norm_num) (by norm_num)]
    norm_num [dropCurve]
  refine ⟨le_limitAtZero_add_integral_one concaveOn_dropCurve hnn, by simp [dropCurve], ?_⟩
  rw [hlim, hzero 1 zero_le_one le_rfl, add_zero]

/-- **`mul_le_revenueCurve` bounds `c q`, not the revenue `c · Pr[V ≥ c]`.** For the top-atom law
the price `1` is accepted with probability `1/2`. At `q = 1/4` the lemma gives
`1 · 1/4 ≤ R (1/4) = 1/4`, while posting `1` earns `1/2 > R (1/4)`. -/
example : (1 : ℝ) * (1 / 4) ≤ revenueCurve topAtom (1 / 4) ∧
    revenueCurve topAtom (1 / 4) < 1 * acceptProb topAtom 1 := by
  have hacc : acceptProb topAtom 1 = 1 / 2 := by
    rw [acceptProb_topAtom ⟨zero_le_one, le_rfl⟩]; norm_num
  refine ⟨mul_le_revenueCurve ⟨by norm_num, by norm_num⟩ (by rw [hacc]; norm_num), ?_⟩
  rw [revenueCurve_topAtom ⟨by norm_num, by norm_num⟩, hacc, min_eq_left (by norm_num)]
  norm_num

/-- **`topAlloc_le` uses `0 ≤ M`.** For the allocation `Q ≡ -2` no level `u ∈ (0, 1]` is exceeded,
so `topAlloc` is `0`, above `M = -1` although `Q ≤ -1` everywhere. -/
example : (∀ t : ℝ, 0 ≤ t → (fun _ : ℝ => (-2 : ℝ)) t ≤ -1) ∧
    -1 < topAlloc topAtom (fun _ => -2) := by
  refine ⟨fun _ _ => by norm_num, ?_⟩
  have hset : {u : ℝ | 0 < levelProb topAtom (fun _ => -2) u} ⊆ Iio (-2) := by
    intro u hu
    by_contra h
    simp only [mem_Iio, not_lt] at h
    have hempty : {t : ℝ | u < (fun _ : ℝ => (-2 : ℝ)) (max t 0)} = ∅ := by
      ext t
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact h
    have h0 : levelProb topAtom (fun _ => -2) u = 0 := by
      rw [levelProb, hempty, measureReal_empty]
    change 0 < levelProb topAtom (fun _ => -2) u at hu
    rw [h0] at hu
    exact lt_irrefl _ hu
  have hnull : (volume.restrict (Ioc (0 : ℝ) 1)).real (Iio (-2)) = 0 := by
    rw [measureReal_restrict_apply measurableSet_Iio]
    have hi : Iio (-2 : ℝ) ∩ Ioc 0 1 = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; linarith
    rw [hi, measureReal_empty]
  have hle := measureReal_mono (μ := volume.restrict (Ioc (0 : ℝ) 1)) hset
  rw [hnull] at hle
  have htop : topAlloc topAtom (fun _ => -2) = 0 := le_antisymm hle measureReal_nonneg
  rw [htop]; norm_num

/-! ### Equal-revenue tail at every price -/

-- The tail is `1` at every price `c ≤ 1`, including `0` and negative prices, and `1 / c` for
-- `c ≥ 1`.
example : acceptProb pareto (-3) = 1 ∧ acceptProb pareto 0 = 1 ∧ acceptProb pareto (1 / 2) = 1 ∧
    acceptProb pareto 1 = 1 ∧ acceptProb pareto 4 = 1 / 4 :=
  ⟨acceptProb_pareto_of_le (by norm_num), acceptProb_pareto_of_le (by norm_num),
    acceptProb_pareto_of_le (by norm_num), acceptProb_pareto_of_le le_rfl,
    acceptProb_pareto (by norm_num)⟩

-- The formula `min 1 (1 / c)` is the tail only for `c > 0`: at `c = 0` it is `0`, by Lean's
-- `1 / 0 = 0`, while the tail is `1`.
example : min (1 : ℝ) (1 / 0) = 0 ∧ min (1 : ℝ) (1 / 0) ≠ acceptProb pareto 0 := by
  rw [acceptProb_pareto_of_le (by norm_num)]; norm_num

/-! ### Masses of levels for general measures and allocations

`levelProb` is a real mass, a probability only for a probability law, and `quantileAlloc` counts
only levels in `(0, 1]`, so it is the allocation in quantile space only for allocations in
`[0, 1]`. -/

private lemma levelProb_dirac_const (c u : ℝ) :
    levelProb (Measure.dirac (0 : ℝ)) (fun _ => c) u = if u < c then 1 else 0 := by
  by_cases h : u < c
  · have hs : {t : ℝ | u < (fun _ : ℝ => c) (max t 0)} = univ := by ext t; simp [h]
    rw [levelProb, hs]; simp [h]
  · have hs : {t : ℝ | u < (fun _ : ℝ => c) (max t 0)} = ∅ := by ext t; simp [h]
    rw [levelProb, hs]; simp [h]

private lemma setOf_lt_levelProb_dirac {c q : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) :
    {u : ℝ | q < levelProb (Measure.dirac (0 : ℝ)) (fun _ => c) u} = Iio c := by
  ext u
  simp only [mem_ofPred_eq, mem_Iio, levelProb_dirac_const]
  split_ifs with h
  · exact iff_of_true hq.2 h
  · exact iff_of_false (not_lt.2 hq.1) h

-- For the finite measure `2 δ₀`, not a probability law, the level `1/2` of `Q ≡ 1` has mass `2`.
example : levelProb (2 • Measure.dirac (0 : ℝ)) (fun _ => 1) (1 / 2) = 2 := by
  have hs : {t : ℝ | (1 / 2 : ℝ) < (fun _ : ℝ => (1 : ℝ)) (max t 0)} = univ := by
    ext t; simp only [mem_ofPred_eq, mem_univ, iff_true]; norm_num
  rw [levelProb, hs, measureReal_def, smul_apply, measure_univ]
  norm_num

-- Control: for the probability law `δ₀` the same level has probability `1`.
example : levelProb (Measure.dirac (0 : ℝ)) (fun _ => 1) (1 / 2) = 1 := by
  rw [levelProb_dirac_const]; norm_num

-- For the probability law `δ₀` and `Q ≡ 2`, an allocation outside `[0, 1]`, the quantile
-- allocation at `1/2` is `1`, not `2`: only levels in `(0, 1]` are counted.
private lemma quantileAlloc_dirac_two :
    quantileAlloc (Measure.dirac (0 : ℝ)) (fun _ => 2) (1 / 2) = 1 := by
  have hI : Iio (2 : ℝ) ∩ Ioc 0 1 = Ioc 0 1 := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Ioc]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by linarith [h.2], h⟩
  rw [quantileAlloc, setOf_lt_levelProb_dirac ⟨by norm_num, by norm_num⟩,
    measureReal_restrict_apply measurableSet_Iio, hI, Real.volume_real_Ioc_of_le zero_le_one,
    sub_zero]

example : quantileAlloc (Measure.dirac (0 : ℝ)) (fun _ => 2) (1 / 2) = 1 ∧
    quantileAlloc (Measure.dirac (0 : ℝ)) (fun _ => 2) (1 / 2) ≠ 2 := by
  rw [quantileAlloc_dirac_two]; norm_num

-- Control: for the allocation `Q ≡ 1/2`, inside `[0, 1]`, the quantile allocation at `1/2` is the
-- allocation `1/2` itself.
example : quantileAlloc (Measure.dirac (0 : ℝ)) (fun _ => 1 / 2) (1 / 2) = 1 / 2 := by
  rw [quantileAlloc, setOf_lt_levelProb_dirac ⟨by norm_num, by norm_num⟩,
    uniform_real_Iio ⟨by norm_num, by norm_num⟩]

/-! ### Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_payment_le_virtualRevenue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_payment_le_virtualRevenue

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_payment_le_virtualRevenue_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_payment_le_virtualRevenue_of_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.quantileAlloc_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quantileAlloc_ae_eq

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.map_quantilePrice_restrict_Ioc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms map_quantilePrice_restrict_Ioc

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.rearrangement_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rearrangement_ae_eq

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.tendsto_limitAtZero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_limitAtZero

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integrableOn_rightSlope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrableOn_rightSlope

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.eq_limitAtZero_add_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eq_limitAtZero_add_integral

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.le_limitAtZero_add_integral_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms le_limitAtZero_add_integral_one

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.topAlloc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms topAlloc_le

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound.0.MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound.not_integrable_id_pareto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_integrable_id_pareto

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound.0.MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound.topAlloc_P2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms topAlloc_P2

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound.0.MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound.limitAtZero_topAtom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms limitAtZero_topAtom

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound.0.MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound.revenue_Q1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms revenue_Q1

end MathlibExtTest.GameTheory.MechanismDesign.VirtualRevenueBound
