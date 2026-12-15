/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Survival.CoxHazard
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# An exponential clock and a uniform mark

A Cox first point is measurable for a jointly measurable bounded nonnegative rate. Its finite-time
law follows from the survival function. Marking it by a uniform random variable with threshold
`m * (b+d) < b` gives the division density without a positive-total-rate hypothesis.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma rate_int {r : ℝ → ℝ} (hr : Measurable r) {C : ℝ}
    (hn : ∀ s, 0 ≤ r s) (hC : ∀ s, r s ≤ C) (a b : ℝ) : IntervalIntegrable r volume a b := by
  have h (u v : ℝ) : IntegrableOn r (Ioc u v) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top hr.aestronglyMeasurable C <|
      ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]; exact hC x
  exact ⟨h a b, h b a⟩

private lemma measurable_coxFirstPoint (r : ℝ → ℝ) : Measurable (coxFirstPoint r) := by
  apply Monotone.measurable
  intro e₁ e₂ h
  unfold coxFirstPoint
  exact le_iInf₂ fun t ht => iInf₂_le_of_le t (h.trans ht) le_rfl

private noncomputable def eventDensity (r : ℝ → ℝ) (s : ℝ) : ℝ :=
  r s * Real.exp (-integratedIntensity r s)

private lemma eventDensity_int {r : ℝ → ℝ} (hr : Measurable r) {C : ℝ}
    (hn : ∀ s, 0 ≤ r s) (hC : ∀ s, r s ≤ C) (T : ℝ) :
    IntegrableOn (eventDensity r) (Ioc 0 T) := by
  have hi := rate_int hr hn hC
  have hE : Measurable (eventDensity r) := hr.mul <|
    Real.measurable_exp.comp (intervalIntegral.continuous_primitive hi 0).measurable.neg
  refine IntegrableOn.of_bound measure_Ioc_lt_top hE.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc 0 T))]
    with s hs
  have hx : Real.exp (-integratedIntensity r s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (intervalIntegral.integral_nonneg hs.1.le (fun _ _ => hn _)))
  rw [Real.norm_eq_abs, eventDensity, abs_of_nonneg (mul_nonneg (hn s) (Real.exp_pos _).le)]
  exact (mul_le_of_le_one_right (hn s) hx).trans (hC s)

private lemma cox_event_cdf {r : ℝ → ℝ} (hr : Measurable r) {C : ℝ}
    (hn : ∀ s, 0 ≤ r s) (hC : ∀ s, r s ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    expMeasure 1 {e | coxFirstPoint r e ≤ ENNReal.ofReal t} =
      ENNReal.ofReal (∫ s in (0 : ℝ)..t, eventDensity r s) := by
  have hi := rate_int hr hn hC
  have he : {e | coxFirstPoint r e ≤ ENNReal.ofReal t} = Iic (integratedIntensity r t) := by
    ext e
    simpa only [mem_ofPred_eq, mem_Iic, not_lt] using
      (ofReal_lt_coxFirstPoint_iff hn hi (e := e) ht).not
  let _ := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  have hI : 0 ≤ integratedIntensity r t := intervalIntegral.integral_nonneg ht (fun u _ => hn u)
  rw [he, ← ofReal_cdf, cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 1), ite_eq_left hI, one_mul]
  congr 1
  have hs := exp_neg_integral_eq_one_sub_integral (hi 0 t)
  simp only [eventDensity, integratedIntensity]
  linarith only [hs]

private noncomputable def finiteClockLaw (r : ℝ → ℝ) (T : ℝ) : Measure ℝ :=
  ((expMeasure 1).restrict {e | coxFirstPoint r e ≤ ENNReal.ofReal T}).map
    (fun e => (coxFirstPoint r e).toReal)

private lemma cutoff_le_iff {z : ℝ≥0∞} {T t : ℝ} (ht : 0 ≤ t)
    (h : z ≤ ENNReal.ofReal T) : z.toReal ≤ t ↔ z ≤ ENNReal.ofReal t := by
  have hz : z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  rw [← ENNReal.toReal_le_toReal hz ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht]

private lemma finiteClockLaw_apply_Iic {r : ℝ → ℝ} (hr : Measurable r) {C : ℝ}
    (hn : ∀ s, 0 ≤ r s) (hC : ∀ s, r s ≤ C) {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    finiteClockLaw r T (Iic t) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..(min t T), eventDensity r s) ∨ t < 0 := by
  by_cases ht : 0 ≤ t
  · left
    unfold finiteClockLaw
    rw [Measure.map_apply (measurable_coxFirstPoint r).ennreal_toReal measurableSet_Iic,
      Measure.restrict_apply ((measurable_coxFirstPoint r).ennreal_toReal measurableSet_Iic)]
    have hm : (fun e => (coxFirstPoint r e).toReal) ⁻¹' Iic t ∩
        {e | coxFirstPoint r e ≤ ENNReal.ofReal T} =
          {e | coxFirstPoint r e ≤ ENNReal.ofReal (min t T)} := by
      ext e
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq, ENNReal.ofReal_min,
        le_min_iff]
      exact and_congr_left fun h => cutoff_le_iff ht h
    rw [hm, cox_event_cdf hr hn hC (le_min ht hT)]
  · exact Or.inr (lt_of_not_ge ht)

private lemma clock_density {r : ℝ → ℝ} (hr : Measurable r) {C : ℝ}
    (hn : ∀ s, 0 ≤ r s) (hC : ∀ s, r s ≤ C) {T : ℝ} (hT : 0 ≤ T) :
    finiteClockLaw r T = (volume.restrict (Ioc 0 T)).withDensity
      (fun s => ENNReal.ofReal (eventDensity r s)) := by
  let _ := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  have : IsFiniteMeasure (finiteClockLaw r T) := by unfold finiteClockLaw; infer_instance
  apply Measure.ext_of_Iic
  intro t
  rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  by_cases ht : 0 ≤ t
  · have hcut : Iic t ∩ Ioc 0 T = Ioc 0 (min t T) := by ext s; simp [le_min_iff]; tauto
    rw [hcut, ← ofReal_integral_eq_lintegral_ofReal
      (eventDensity_int hr hn hC (min t T))
      (ae_of_all _ fun u => mul_nonneg (hn u) (Real.exp_pos _).le),
      ← intervalIntegral.integral_of_le (le_min ht hT)]
    exact (finiteClockLaw_apply_Iic hr hn hC hT t).resolve_right (not_lt_of_ge ht)
  · have hcut : Iic t ∩ Ioc 0 T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      exact ht (hs.2.1.le.trans hs.1)
    rw [hcut, setLIntegral_empty]
    unfold finiteClockLaw
    rw [Measure.map_apply (measurable_coxFirstPoint r).ennreal_toReal measurableSet_Iic]
    have he : (fun e => (coxFirstPoint r e).toReal) ⁻¹' Iic t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun e h => ht (ENNReal.toReal_nonneg.trans h)
    rw [he, measure_empty]

private lemma uniform_split_mass {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) :
    (volume.restrict (Icc (0 : ℝ) 1)) {m | m * (b + d) < b} =
      ENNReal.ofReal (b / (b + d)) := by
  by_cases h : 0 < b + d
  · have h₁ : b / (b + d) ≤ 1 := (div_le_one h).mpr (le_add_of_nonneg_right hd)
    have he : {m | m * (b + d) < b} = Iio (b / (b + d)) := by
      ext m
      exact (lt_div_iff₀ h).symm
    rw [he, Measure.restrict_apply measurableSet_Iio]
    have hx : Iio (b / (b + d)) ∩ Icc 0 1 = Ico 0 (b / (b + d)) := by
      ext m
      exact ⟨fun hm => ⟨hm.2.1, hm.1⟩, fun hm => ⟨hm.2, hm.1, hm.2.le.trans h₁⟩⟩
    rw [hx, Real.volume_Ico, sub_zero]
  · have hb0 : b = 0 := by linarith
    have hd0 : d = 0 := by linarith
    simp [hb0, hd0]

private lemma density_mul_split {b d H : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) :
    ENNReal.ofReal ((b + d) * Real.exp (-H)) * ENNReal.ofReal (b / (b + d)) =
      ENNReal.ofReal (b * Real.exp (-H)) := by
  rw [← ENNReal.ofReal_mul (mul_nonneg (add_nonneg hb hd) (Real.exp_pos _).le)]
  congr 1
  by_cases h : b + d = 0
  · have hb0 : b = 0 := by linarith
    simp [hb0]
  · field_simp

private lemma marked_division_density {b d : ℝ → ℝ} (hb : Measurable b) (hd : Measurable d)
    {C : ℝ} (hb0 : ∀ s, 0 ≤ b s) (hd0 : ∀ s, 0 ≤ d s) (hbd : ∀ s, b s + d s ≤ C)
    {T : ℝ} (hT : 0 ≤ T) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ p : ℝ × ℝ, (if p.2 * (b p.1 + d p.1) < b p.1 then φ p.1 else 0)
        ∂(finiteClockLaw (b + d) T).prod (volume.restrict (Icc (0 : ℝ) 1))) =
      ∫⁻ s in Ioc 0 T, ENNReal.ofReal (b s * Real.exp (-integratedIntensity (b + d) s)) * φ s := by
  classical
  let J := volume.restrict (Icc (0 : ℝ) 1)
  let R := b + d
  have hR0 (s : ℝ) : 0 ≤ R s := add_nonneg (hb0 s) (hd0 s)
  have hRC (s : ℝ) : R s ≤ C := hbd s
  have hRm : Measurable R := hb.add hd
  let g : ℝ × ℝ → ℝ≥0∞ := fun p => if p.2 * R p.1 < b p.1 then φ p.1 else 0
  have hg : Measurable g := (hφ.comp measurable_fst).ite
    (measurableSet_lt (measurable_snd.mul (hRm.comp measurable_fst)) (hb.comp measurable_fst))
    measurable_const
  have hinside (s : ℝ) : (∫⁻ m, g (s,m) ∂J) = φ s * ENNReal.ofReal (b s / R s) := by
    have hms : MeasurableSet {m : ℝ | m * R s < b s} :=
      measurableSet_lt (measurable_id.mul_const (R s)) measurable_const
    calc
      _ = ∫⁻ m, {m | m * R s < b s}.indicator (fun _ => φ s) m ∂J := rfl
      _ = φ s * J {m | m * R s < b s} := lintegral_indicator_const hms _
      _ = _ := congrArg (φ s * ·) (uniform_split_mass (hb0 s) (hd0 s))
  change (∫⁻ p, g p ∂(finiteClockLaw R T).prod J) = _
  rw [lintegral_prod _ hg.aemeasurable]
  simp_rw [hinside]
  rw [clock_density hRm hR0 hRC hT]
  have hAc : Continuous (integratedIntensity R) :=
    intervalIntegral.continuous_primitive (rate_int hRm hR0 hRC) 0
  have hD : Measurable (fun s => ENNReal.ofReal (eventDensity R s)) :=
    (hRm.mul (Real.measurable_exp.comp hAc.measurable.neg)).ennreal_ofReal
  have hφp : Measurable (fun s => φ s * ENNReal.ofReal (b s / R s)) :=
    hφ.mul ((hb.div hRm).ennreal_ofReal)
  calc
    _ = ∫⁻ s in Ioc 0 T, ENNReal.ofReal (eventDensity R s) *
        (φ s * ENNReal.ofReal (b s / R s)) :=
      lintegral_withDensity_eq_lintegral_mul _ hD hφp
    _ = _ := by
      apply lintegral_congr
      intro s
      change ENNReal.ofReal (R s * Real.exp (-integratedIntensity R s)) *
        (φ s * ENNReal.ofReal (b s / R s)) = _
      rw [mul_comm (φ s), ← mul_assoc]
      exact congrArg (· * φ s) (density_mul_split (H := integratedIntensity R s) (hb0 s) (hd0 s))

/-- Measurability of a Cox first point with a measurable family of bounded rates. -/
theorem measurable_coxFirstPoint_param {Y : Type*} [MeasurableSpace Y]
    {r : Y → ℝ → ℝ} (hm : Measurable (Function.uncurry r)) {C : ℝ}
    (hr : ∀ y s, 0 ≤ r y s) (hC : ∀ y s, r y s ≤ C) :
    Measurable (fun p : Y × ℝ => coxFirstPoint (r p.1) p.2) := by
  refine measurable_of_Ioi fun v => ?_
  by_cases hv : v = ⊤
  · subst v
    simp
  lift v to ℝ≥0 using hv
  have he : (fun p : Y × ℝ => coxFirstPoint (r p.1) p.2) ⁻¹' Ioi (v : ℝ≥0∞) =
      {p : Y × ℝ | integratedIntensity (r p.1) v < p.2} := by
    ext p
    change (v : ℝ≥0∞) < coxFirstPoint (r p.1) p.2 ↔ _
    exact (ENNReal.ofReal_coe_nnreal ▸ ofReal_lt_coxFirstPoint_iff (hr p.1)
      (rate_int hm.of_uncurry_left (hr p.1) (hC p.1)) (e := p.2) v.2)
  rw [he]
  have hI : Measurable (fun y => integratedIntensity (r y) v) := by
    have heq : (fun y => integratedIntensity (r y) v) = (fun y => ∫ s in Ioc (0 : ℝ) v, r y s) :=
      funext fun y => intervalIntegral.integral_of_le (μ := volume) v.2
    rw [heq]
    exact (hm.stronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Ioc (0 : ℝ) v))).measurable
  exact measurableSet_lt (hI.comp measurable_fst) measurable_snd

private lemma eq_of_forall_nnreal_lt_iff {x y : ℝ≥0∞}
    (h : ∀ u : ℝ≥0, (u : ℝ≥0∞) < x ↔ (u : ℝ≥0∞) < y) : x = y := by
  apply le_antisymm
  · by_contra! hxy
    have hy : y ≠ ⊤ := ne_top_of_lt hxy
    lift y to ℝ≥0 using hy
    exact lt_irrefl _ ((h y).mp hxy)
  · by_contra! hxy
    have hx : x ≠ ⊤ := ne_top_of_lt hxy
    lift x to ℝ≥0 using hx
    exact lt_irrefl _ ((h x).mpr hxy)

/-- The survival comparisons at all finite ages determine the first point, including infinity. -/
theorem lifetime_eq_coxFirstPoint {r : ℝ → ℝ} (hr : Measurable r) {C : ℝ}
    (hn : ∀ s, 0 ≤ r s) (hC : ∀ s, r s ≤ C) {e : ℝ} {life : ℝ≥0∞}
    (hl : ∀ u : ℝ≥0, (u : ℝ≥0∞) < life ↔ integratedIntensity r u < e) :
    life = coxFirstPoint r e := by
  apply eq_of_forall_nnreal_lt_iff
  intro u
  refine (hl u).trans ?_
  exact ((ENNReal.ofReal_coe_nnreal : ENNReal.ofReal (u : ℝ) = (u : ℝ≥0∞)) ▸
    ofReal_lt_coxFirstPoint_iff hn (rate_int hr hn hC) u.2).symm

/-- Integrating the independent unit exponential clock and uniform mark gives the division
density `b * exp (-∫ (b+d))` up to the horizon. The contribution is zero when both rates vanish. -/
theorem lintegral_marked_clock {b d : ℝ → ℝ} (hb : Measurable b) (hd : Measurable d)
    {C : ℝ} (hb0 : ∀ s, 0 ≤ b s) (hd0 : ∀ s, 0 ≤ d s) (hbd : ∀ s, b s + d s ≤ C)
    {T : ℝ} (hT : 0 ≤ T) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ p : ℝ × ℝ, (let L := coxFirstPoint (b + d) p.1; let s := L.toReal;
        if L ≤ ENNReal.ofReal T ∧ p.2 * (b s + d s) < b s then φ s else 0)
        ∂(expMeasure 1).prod (volume.restrict (Icc (0 : ℝ) 1))) =
      ∫⁻ s in Ioc 0 T, ENNReal.ofReal (b s * Real.exp (-integratedIntensity (b + d) s)) * φ s := by
  classical
  let _ := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  let R := b + d
  let W := coxFirstPoint R
  let L := fun e => (W e).toReal
  let J := volume.restrict (Icc (0 : ℝ) 1)
  let S := {e | W e ≤ ENNReal.ofReal T}
  let f : ℝ × ℝ → ℝ≥0∞ := fun p => if p.2 * (b p.1 + d p.1) < b p.1 then φ p.1 else 0
  have hf : Measurable f := (hφ.comp measurable_fst).ite
    (measurableSet_lt (measurable_snd.mul ((hb.add hd).comp measurable_fst))
      (hb.comp measurable_fst)) measurable_const
  have hL : Measurable L := (measurable_coxFirstPoint R).ennreal_toReal
  have hS : MeasurableSet S := measurableSet_le (measurable_coxFirstPoint R) measurable_const
  have hmap : (((expMeasure 1).restrict S).prod J).map (Prod.map L id) =
      (finiteClockLaw R T).prod J := by
    simpa only [Measure.map_id, finiteClockLaw] using
      (Measure.map_prod_map ((expMeasure 1).restrict S) J hL measurable_id).symm
  calc
    _ = ∫⁻ p, (S ×ˢ (univ : Set ℝ)).indicator (f ∘ Prod.map L id) p ∂(expMeasure 1).prod J := by
      apply lintegral_congr
      intro p
      change (if W p.1 ≤ ENNReal.ofReal T ∧ p.2 * (b (L p.1) + d (L p.1)) < b (L p.1)
        then φ (L p.1) else 0) = _
      by_cases hp : p.1 ∈ S
      · have hps : p ∈ S ×ˢ (univ : Set ℝ) := ⟨hp, mem_univ _⟩
        rw [indicator_of_mem hps]
        simp only [S, mem_ofPred_eq] at hp
        simp [hp, f]
      · have hnps : p ∉ S ×ˢ (univ : Set ℝ) := fun hk => hp hk.1
        rw [indicator_of_notMem hnps]
        exact ite_eq_right fun hk => hp hk.1
    _ = ∫⁻ p, f (Prod.map L id p) ∂((expMeasure 1).restrict S).prod J := by
      rw [lintegral_indicator (hS.prod MeasurableSet.univ),
        Measure.restrict_prod_eq_prod_univ]
      rfl
    _ = ∫⁻ p, f p ∂(finiteClockLaw R T).prod J := by
      rw [← hmap]
      exact (lintegral_map hf (hL.prodMap measurable_id)).symm
    _ = _ := marked_division_density hb hd hb0 hd0 hbd hT hφ

/-- A unit exponential variable exceeds a nonnegative threshold with the exponential tail. -/
lemma expMeasure_one_Ioi {t : ℝ} (ht : 0 ≤ t) :
    expMeasure 1 (Ioi t) = ENNReal.ofReal (Real.exp (-t)) := by
  let _ := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  have hI : expMeasure 1 (Iic t) = ENNReal.ofReal (1 - Real.exp (-t)) := by
    rw [← ofReal_cdf, cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 1), ite_eq_left ht, one_mul]
  have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, hI,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr he), sub_sub_cancel]

/-- The event occurs after age `T` precisely when the accumulated hazard is below the clock. -/
theorem expMeasure_one_cox_tail {r : ℝ → ℝ} (hm : Measurable r) {C T : ℝ}
    (hr : ∀ u, 0 ≤ r u) (hC : ∀ u, r u ≤ C) (hT : 0 ≤ T) :
    expMeasure 1 {e | ENNReal.ofReal T < coxFirstPoint r e} =
      ENNReal.ofReal (Real.exp (-integratedIntensity r T)) := by
  have hset : {e | ENNReal.ofReal T < coxFirstPoint r e} = Ioi (integratedIntensity r T) := by
    ext e
    exact ofReal_lt_coxFirstPoint_iff hr (rate_int hm hr hC) hT
  rw [hset]
  exact expMeasure_one_Ioi (intervalIntegral.integral_nonneg hT (fun u _ => hr u))

/-- A measurable nonnegative bounded rate is integrable over any finite age interval. -/
theorem intervalIntegrable_of_measurable_bounded_nonneg {r : ℝ → ℝ} (hr : Measurable r)
    {C : ℝ} (hn : ∀ s, 0 ≤ r s) (hC : ∀ s, r s ≤ C) (a b : ℝ) :
    IntervalIntegrable r volume a b :=
  rate_int hr hn hC a b

end ProbabilityTheory
