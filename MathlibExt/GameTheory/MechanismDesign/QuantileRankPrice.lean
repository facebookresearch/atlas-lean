/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
public import MathlibExt.GameTheory.MechanismDesign.UniformRankLaw
public import MathlibExt.GameTheory.MechanismDesign.RankIntegral
public import MathlibExt.GameTheory.MechanismDesign.RightSlopeIntegral
public import MathlibExt.GameTheory.MechanismDesign.SingleSamplePricing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set Filter Finset
open scoped ENNReal Topology
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.Probability.Statistics.Measurement
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (quantileLaw rightSlope)

namespace MathlibExt.GameTheory.MechanismDesign.BulowKlemperer

private theorem unitLaw_ae_Ioo : ∀ᵐ x ∂quantileLaw, x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hne : ∀ᵐ x ∂quantileLaw, x ≠ 1 := by
    rw [ae_iff]
    simp [quantileLaw]
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc, hne] with x hx hn
  exact ⟨hx.1, lt_of_le_of_ne hx.2 hn⟩

private theorem reflect_map : quantileLaw.map (fun x : ℝ => 1 - x) = quantileLaw := by
  apply Measure.ext_of_Iic
  intro x
  have hm : Measurable (fun x : ℝ => 1 - x) := measurable_const.sub measurable_id
  rw [Measure.map_apply hm measurableSet_Iic]
  rw [quantileLaw, Measure.restrict_apply (hm measurableSet_Iic),
    Measure.restrict_apply measurableSet_Iic]
  have he : (fun y : ℝ => 1 - y) ⁻¹' Set.Iic x ∩ Set.Ioc 0 1 = Set.Ici (1-x) ∩ Set.Ioc 0 1 := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
    exact and_congr_left' (by constructor <;> intro h <;> linarith)
  rw [he]
  by_cases h0 : x < 0
  · have hl : Set.Ici (1-x) ∩ Set.Ioc (0 : ℝ) 1 = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.notMem_empty, iff_false]
      rintro ⟨h,h'⟩; linarith [h'.2]
    have hr : Set.Iic x ∩ Set.Ioc (0 : ℝ) 1 = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.notMem_empty, iff_false]
      rintro ⟨h,h'⟩; linarith [h'.1]
    rw [hl, hr]
  · by_cases h1 : 1 ≤ x
    · have hl : Set.Ici (1-x) ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 1 :=
        Set.inter_eq_right.mpr (fun y hy => show 1 - x ≤ y by linarith [hy.1])
      have hr : Set.Iic x ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 1 :=
        Set.inter_eq_right.mpr (fun _ hy => hy.2.trans h1)
      rw [hl, hr]
    · have hn : 0 < 1 - x := by linarith
      have hl : Set.Ici (1-x) ∩ Set.Ioc (0 : ℝ) 1 = Set.Icc (1-x) 1 := by
        ext y
        exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hn.trans_le h.1,h.2⟩⟩
      have hr : Set.Iic x ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 x := by
        ext y
        exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans (le_of_not_ge h1)⟩⟩
      rw [hl, hr, Real.volume_Icc, Real.volume_Ioc]
      congr 1
      ring

private lemma reflect_ae (f : ℝ → ℝ) (hf : AEMeasurable f quantileLaw) :
    AEMeasurable (fun x => f (1 - x)) quantileLaw :=
  hf.comp_quasiMeasurePreserving (⟨measurable_const.sub measurable_id, reflect_map⟩ :
    MeasurePreserving (fun x : ℝ => 1 - x) quantileLaw quantileLaw).quasiMeasurePreserving

private lemma reflect_quantile_map (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h0 : ν (Set.Iio 0) = 0) :
    quantileLaw.map (fun x => quantilePrice ν (1-x)) = ν := by
  have hv : AEMeasurable (quantilePrice ν) quantileLaw :=
    aemeasurable_restrict_of_antitoneOn measurableSet_Ioc (antitoneOn_quantilePrice h0)
  have hr : MeasurePreserving (fun x : ℝ => 1 - x) quantileLaw quantileLaw :=
    ⟨measurable_const.sub measurable_id, reflect_map⟩
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply_of_aemeasurable (reflect_ae _ hv) measurableSet_Iic]
  have hmap : quantileLaw.map (quantilePrice ν) = ν := map_quantilePrice_restrict_Ioc h0
  conv_rhs => rw [← hmap, Measure.map_apply_of_aemeasurable hv measurableSet_Iic]
  change quantileLaw ((fun y : ℝ => 1-y) ⁻¹' (quantilePrice ν ⁻¹' Set.Iic x)) =
    quantileLaw (quantilePrice ν ⁻¹' Set.Iic x)
  have hm : NullMeasurableSet (quantilePrice ν ⁻¹' Set.Iic x) quantileLaw :=
    hv.nullMeasurable measurableSet_Iic
  exact hr.measure_preimage hm

private theorem measurable_winReport (n : ℕ) :
    Measurable (fun t : Fin (n+2) → ℝ => t (vickreyWinner t)) := by
  have h : (fun t : Fin (n+2) → ℝ => t (vickreyWinner t)) =
      fun t => ∑ j, t j * (QuasilinearMechanism.vickrey (n+2)).alloc t j :=
    funext fun t => (sum_mul_vickrey_alloc id t).symm
  rw [h]
  exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul
    (measurable_vickrey_alloc j)

/-- Almost surely every uniform quantile coordinate is interior to the unit interval. -/
lemma unitRank_ae_Ioo (n : ℕ) :
    ∀ᵐ t ∂Measure.pi (fun _ : Fin (n+2) => quantileLaw), ∀ j, t j ∈ Set.Ioo (0 : ℝ) 1 :=
  ae_forall_mem _ unitLaw_ae_Ioo

private lemma density_integral {g w : ℝ → ℝ} (hw : Measurable w)
    (hw0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w x) :
    (∫ x, g x ∂(quantileLaw.withDensity fun x => ENNReal.ofReal (w x))) =
      ∫ x, w x * g x ∂quantileLaw := by
  let u (x : ℝ) := (w x).toNNReal
  have hu : Measurable u := hw.real_toNNReal
  have hw' : (fun x => ENNReal.ofReal (w x)) = fun x => ((u x : NNReal) : ENNReal) := rfl
  rw [hw', integral_withDensity_eq_integral_smul hu]
  apply integral_congr_ae
  filter_upwards [unitLaw_ae_Ioo] with x hx
  change ((u x : NNReal) : ℝ) * g x = _
  rw [Real.coe_toNNReal _ (hw0 x ⟨hx.1.le,hx.2.le⟩)]

/-- Exact weighted raw-revenue formula for the actual no-reserve price on `n+2`
i.i.d. nonnegative draws. Ties are not removed from the second rank. -/
theorem integral_vickreyPrice_eq_weighted_raw (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h0 : ν (Set.Iio 0) = 0) (n : ℕ) :
    (∫ t, vickreyPrice t ∂Measure.pi (fun _ : Fin (n+2) => ν)) =
      ((n : ℝ)+2) * ((n : ℝ)+1) * ∫ q in (0 : ℝ)..1, revenueCurve ν q * (1-q)^n := by
  let f (x : ℝ) := quantilePrice ν (1-x)
  let M := Measure.pi fun _ : Fin (n+2) => quantileLaw
  let b (x : Fin (n+2) → ℝ) (i : Fin (n+2)) := f (x i)
  have hf : AEMeasurable f quantileLaw := reflect_ae _
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc (antitoneOn_quantilePrice h0))
  have hν : quantileLaw.map f = ν := reflect_quantile_map ν h0
  have : IsProbabilityMeasure (quantileLaw.map f) := hν ▸ inferInstance
  have hbmap : M.map b = Measure.pi (fun _ : Fin (n+2) => ν) := by
    rw [Measure.pi_map_pi (fun _ => hf)]
    exact congrArg Measure.pi (funext fun _ => hν)
  have hb : AEMeasurable b M := AEMeasurable.of_eval fun i => hf.comp_quasiMeasurePreserving
    (measurePreserving_eval _ i).quasiMeasurePreserving
  rw [← hbmap, integral_map hb measurable_vickreyPrice.aestronglyMeasurable]
  have he : (fun t => vickreyPrice (b t)) =ᵐ[M] fun t => f (vickreyPrice t) := by
    filter_upwards [unitRank_ae_Ioo n] with t ht
    have hmono : MonotoneOn f (Set.Ioo (0 : ℝ) 1) := by
      intro a ha c hc hac
      exact antitoneOn_quantilePrice h0 (show 1-c ∈ Set.Ioc 0 1 from
        ⟨by linarith [hc.2], by linarith [hc.1]⟩) (show 1-a ∈ Set.Ioc 0 1 from
        ⟨by linarith [ha.2], by linarith [ha.1]⟩) (by linarith)
    exact vickreyPrice_monotone_transform (b := t) (f := f) (by omega) hmono ht
  rw [integral_congr_ae he]
  have hfae : AEStronglyMeasurable f (M.map (fun t => vickreyPrice t)) := by
    rw [secondHighestUnitLaw]
    exact hf.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [← integral_map measurable_vickreyPrice.aemeasurable hfae, secondHighestUnitLaw]
  rw [density_integral (by fun_prop) (fun x hx =>
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hx.2)) (pow_nonneg hx.1 _))]
  have hmul : (fun x : ℝ => ((n : ℝ)+2) * ((n : ℝ)+1) * (1-x) * x^n * f x) =
      fun x => (((n : ℝ)+2) * ((n : ℝ)+1)) * (revenueCurve ν (1-x) * x^n) := by
    funext x
    unfold revenueCurve f
    ring
  rw [hmul, integral_const_mul, quantileLaw, ← intervalIntegral.integral_of_le zero_le_one]
  have h' := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun q => revenueCurve ν q * (1-q)^n) 1
  simp only [sub_self, sub_zero, sub_sub_cancel] at h'
  rw [h']

/-- The exact Vickrey boundary term on `n+2` draws, with no finite-mean assumption. -/
theorem integral_vickreyPrice_eq_rawSlope (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h0 : ν (Set.Iio 0) = 0) (hr : IsRegular ν) (n : ℕ) :
    (∫ t, vickreyPrice t ∂Measure.pi (fun _ : Fin (n+2) => ν)) =
      ((n : ℝ)+2) * limitAtZero (revenueCurve ν) + ((n : ℝ)+2) *
        ∫ q in (0 : ℝ)..1, rightSlope (revenueCurve ν) q * (1-q)^(n+1) := by
  let R := revenueCurve ν
  let s := rightSlope R
  let r (q : ℝ) := limitAtZero R + ∫ z in (0 : ℝ)..q, s z
  have hnn : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ R x := fun x hx =>
    mul_nonneg hx.1.le (quantilePrice_nonneg h0 hx.1 hx.2)
  have hrc : ContinuousOn r (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.add (continuousOn_primitive_rightSlope hr hnn)
  have hEq : EqOn r R (Set.Ioo (0 : ℝ) 1) := fun q hq =>
    (eq_limitAtZero_add_integral hr hnn hq.1 hq.2).symm
  have hd (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) : HasDerivWithinAt r (s q) (Set.Ioi q) q := by
    have hm : ∀ᶠ x in 𝓝 q, x ∈ Set.Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds hq
    have he : r =ᶠ[𝓝[Set.Ioi q] q] R :=
      (hm.filter_mono nhdsWithin_le_nhds).mono fun x hx => hEq hx
    exact (hasDerivWithinAt_rightSlope hr hq).congr_of_eventuallyEq he (hEq hq)
  have hs := intervalIntegrable_rightSlope_zero hr hnn zero_le_one (le_refl (1 : ℝ))
  rw [integral_vickreyPrice_eq_weighted_raw ν h0 n]
  have hi : (∫ q in (0 : ℝ)..1, R q * (1-q)^n) = ∫ q in (0 : ℝ)..1, r q * (1-q)^n :=
    intervalIntegral.integral_congr_ae (by
      rw [uIoc_of_le zero_le_one]
      have hne : ∀ᵐ q ∂volume, q ≠ (1 : ℝ) := by simp [ae_iff]
      filter_upwards [hne] with q hq hs
      rw [hEq ⟨hs.1, lt_of_le_of_ne hs.2 hq⟩])
  change _ = ((n : ℝ)+2) * limitAtZero R + ((n : ℝ)+2) *
    ∫ q in (0 : ℝ)..1, s q * (1-q)^(n+1)
  rw [hi, integral_secondRankRevenue_eq n hrc hs hd]
  simp only [r, intervalIntegral.integral_same, add_zero]
  rfl

theorem map_reflected_profile (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h0 : ν (Set.Iio 0) = 0) (m : ℕ) :
    let f (x : ℝ) := quantilePrice ν (1-x)
    let M := Measure.pi fun _ : Fin m => quantileLaw
    let b (x : Fin m → ℝ) (i : Fin m) := f (x i)
    M.map b = Measure.pi (fun _ : Fin m => ν) ∧ AEMeasurable b M := by
  dsimp only
  have hf := reflect_ae _ (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
    (antitoneOn_quantilePrice h0))
  have hν := reflect_quantile_map ν h0
  have : IsProbabilityMeasure (quantileLaw.map (fun x => quantilePrice ν (1-x))) :=
    hν ▸ inferInstance
  constructor
  · rw [Measure.pi_map_pi (fun _ => hf)]
    exact congrArg Measure.pi (funext fun _ => hν)
  · exact AEMeasurable.of_eval fun i => hf.comp_quasiMeasurePreserving
      (measurePreserving_eval _ i).quasiMeasurePreserving

/-- The runner-up payment is integrable under raw regularity even when a single value has
infinite mean. The factor `1-x` in the rank density cancels the quantile singularity. -/
theorem integrable_vickreyPrice_of_rawRegular (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h0 : ν (Set.Iio 0) = 0) (hr : IsRegular ν) (n : ℕ) :
    Integrable (fun t : Fin (n+2) → ℝ => vickreyPrice t) (Measure.pi fun _ => ν) := by
  let f (x : ℝ) := quantilePrice ν (1-x)
  let M := Measure.pi fun _ : Fin (n+2) => quantileLaw
  let b (t : Fin (n+2) → ℝ) (i : Fin (n+2)) := f (t i)
  have hm := map_reflected_profile ν h0 (n+2)
  have hbmap : M.map b = Measure.pi (fun _ : Fin (n+2) => ν) := hm.1
  rw [← hbmap]
  apply (integrable_map_measure measurable_vickreyPrice.aestronglyMeasurable hm.2).2
  have he : (fun t => vickreyPrice (b t)) =ᵐ[M] fun t => f (vickreyPrice t) := by
    filter_upwards [unitRank_ae_Ioo n] with t ht
    have hq {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) : 1-z ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨sub_pos.mpr hz.2, sub_le_self _ hz.1.le⟩
    have hmono : MonotoneOn f (Set.Ioo (0 : ℝ) 1) := fun a ha c hc hac =>
      antitoneOn_quantilePrice h0 (hq hc) (hq ha) (sub_le_sub_left hac 1)
    exact vickreyPrice_monotone_transform (b := t) (f := f) (by omega) hmono ht
  refine Integrable.congr ?_ he.symm
  have hd : Integrable f (M.map (fun t => vickreyPrice t)) := by
    rw [secondHighestUnitLaw]
    let w (x : ℝ) := ((n : ℝ)+2) * ((n : ℝ)+1) * (1-x) * x^n
    have hw : Measurable w := by fun_prop
    apply (integrable_withDensity_iff hw.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
    let r (q : ℝ) := limitAtZero (revenueCurve ν) + ∫ z in (0 : ℝ)..q, rightSlope (revenueCurve ν) z
    have hnn (q : ℝ) (hq : q ∈ Set.Ioc (0 : ℝ) 1) : 0 ≤ revenueCurve ν q :=
      mul_nonneg hq.1.le (quantilePrice_nonneg h0 hq.1 hq.2)
    have hrc : ContinuousOn r (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.add (continuousOn_primitive_rightSlope hr hnn)
    let g (q : ℝ) := ((n : ℝ)+2) * ((n : ℝ)+1) * (r q * (1-q)^n)
    have hg : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.mul (hrc.mul ((continuous_const.sub continuous_id).pow _).continuousOn)
    have hgi : Integrable g quantileLaw := by
      exact hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hgi' : Integrable (fun q => g (1-q)) quantileLaw :=
      (show MeasurePreserving (fun x : ℝ => 1-x) quantileLaw quantileLaw from
        ⟨measurable_const.sub measurable_id, reflect_map⟩).integrable_comp_of_integrable hgi
    refine hgi'.congr ?_
    filter_upwards [unitLaw_ae_Ioo] with q hq
    have hq' : 1-q ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hq.2, sub_lt_self _ hq.1⟩
    have hw0 : 0 ≤ w q := mul_nonneg (mul_nonneg (by positivity) hq'.1.le) (pow_nonneg hq.1.le _)
    change g (1-q) = f q * (ENNReal.ofReal (w q)).toReal
    rw [ENNReal.toReal_ofReal hw0]
    dsimp [g, r, w, f]
    rw [sub_sub_cancel, ← eq_limitAtZero_add_integral hr hnn hq'.1 hq'.2]
    unfold revenueCurve
    ring
  exact hd.comp_measurable measurable_vickreyPrice

theorem reflect_integral (f : ℝ → ℝ) :
    (∫ q, f (1-q) ∂quantileLaw) = ∫ q, f q ∂quantileLaw := by
  rw [quantileLaw, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one]
  simpa only [sub_self, sub_zero] using
    intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) f 1

private theorem rawSlope_integrable (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h0 : ν (Set.Iio 0) = 0) (hr : IsRegular ν) :
    Integrable (rightSlope (revenueCurve ν)) quantileLaw :=
  integrableOn_rightSlope hr (fun _ hx => mul_nonneg hx.1.le (quantilePrice_nonneg h0 hx.1 hx.2))

theorem reflectedSlope_integrable (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h0 : ν (Set.Iio 0) = 0) (hr : IsRegular ν) :
    Integrable (fun x => rightSlope (revenueCurve ν) (1-x)) quantileLaw :=
  (show MeasurePreserving (fun x : ℝ => 1 - x) quantileLaw quantileLaw from
    ⟨measurable_const.sub measurable_id, reflect_map⟩).integrable_comp_of_integrable
      (rawSlope_integrable ν h0 hr)

/-- The winning virtual surplus in quantile space, before adding the top-tail boundary. -/
theorem integral_highest_rawSlope (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h0 : ν (Set.Iio 0) = 0) (hr : IsRegular ν) (n : ℕ) :
    (∫ t, rightSlope (revenueCurve ν) (1 - t (vickreyWinner t))
      ∂Measure.pi (fun _ : Fin (n+2) => quantileLaw)) = ((n : ℝ)+2) *
        ∫ q in (0 : ℝ)..1, rightSlope (revenueCurve ν) q * (1-q)^(n+1) := by
  let f (x : ℝ) := rightSlope (revenueCurve ν) (1-x)
  let M := Measure.pi fun _ : Fin (n+2) => quantileLaw
  have hfae : AEStronglyMeasurable f (M.map (fun t => t (vickreyWinner t))) := by
    rw [highestUnitLaw]
    exact (reflectedSlope_integrable ν h0 hr).aestronglyMeasurable.mono_ac
      (withDensity_absolutelyContinuous _ _)
  change (∫ t, f (t (vickreyWinner t)) ∂M) = _
  rw [← integral_map (measurable_winReport n).aemeasurable hfae, highestUnitLaw]
  rw [density_integral (by fun_prop) (fun x hx => mul_nonneg (by positivity) (pow_nonneg hx.1 _))]
  have hmul : (fun x : ℝ => ((n : ℝ)+2) * x^(n+1) * f x) =
      fun x => ((n : ℝ)+2) * (rightSlope (revenueCurve ν) (1-x) * x^(n+1)) := by
    funext x
    dsimp [f]
    ring
  rw [hmul, integral_const_mul]
  have he := reflect_integral (fun q => rightSlope (revenueCurve ν) q * (1-q)^(n+1))
  simp only [sub_sub_cancel] at he
  rw [he, quantileLaw, ← intervalIntegral.integral_of_le zero_le_one]

end MathlibExt.GameTheory.MechanismDesign.BulowKlemperer
