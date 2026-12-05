/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.IronedVirtualValuation
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! # Ironing a continuous prior: the tail-integral form

Let `bar` be an ironed virtual value (`IsIronedVirtualValue`) for a positive normalized
density `f` on `[0, h]`, with ordinary virtual value `φ`. For every allocation `Q`
nondecreasing on `[0, h]`,

`∫₀ʰ φ Q f ≤ ∫₀ʰ bar Q f`,

with equality when `Q` is locally constant at every point where the tail inequality of
`bar` is strict. The proof is integration by parts in layer-cake form: writing
`Q t - Q 0 = ∫ 1{y < Q t} dy` and exchanging the order of integration expresses the difference
as an integral over levels `y` of tail integrals of `(bar - φ) f`, which are nonnegative, and
vanish under pooling.

With Myerson's revenue identity `integral_payment_mul_density`, an incentive-compatible
mechanism earns at most `∫ bar Q f - U(0)`, with equality under pooling, and, when individually
rational with allocation probabilities in `[0, 1]`, at most `∫ max(bar f, 0)`. For one bidder, a
posted price at a sign change of the ironed value, outside the strict-gap set, earns at least as
much as every such mechanism.

These results do not construct an ironed value, and do not construct an optimal auction with
several bidders.

## References

* R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58–73, §6, with
  zero revision effects, in the tail formulation of `IronedVirtualValuation`: (6.1)–(6.5)
  construct the ironed value; `integral_sub_eq_layer` is the tail form of the integration by
  parts (6.9); `integral_virtualValue_mul_le` and `integral_virtualValue_mul_eq` are the ironing
  inequality (6.12) and its pooling equality (6.13); and
  `integral_payment_mul_density_le_postedPrice` is the one-bidder case stated after the proof
  of the theorem in §6.
-/

namespace MathlibExt.GameTheory.MechanismDesign.SingleParameter

open Set MeasureTheory Filter

/-! ### Layer-cake summation by parts -/

/-- The report values on `[0, h]` at which `Q` exceeds the level `y`. -/
def layerSet (Q : ℝ → ℝ) (h y : ℝ) : Set ℝ := {t | t ∈ Icc 0 h ∧ y < Q t}

open Classical in
/-- The left end of `layerSet Q h y`, or `h` when it is empty. -/
noncomputable def layerCut (Q : ℝ → ℝ) (h y : ℝ) : ℝ :=
  if (layerSet Q h y).Nonempty then sInf (layerSet Q h y) else h

/-- For `Q` nondecreasing on `[0, h]`, the cut lies in `[0, h]`, `Q` exceeds `y` to its right
and is at most `y` to its left. -/
theorem layerCut_spec {Q : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h) (hQ : MonotoneOn Q (Icc 0 h)) (y : ℝ) :
    layerCut Q h y ∈ Icc 0 h ∧ (∀ t ∈ Icc 0 h, layerCut Q h y < t → y < Q t) ∧
      ∀ t ∈ Icc 0 h, t < layerCut Q h y → Q t ≤ y := by
  have hbdd : BddBelow (layerSet Q h y) := ⟨0, fun t ht ↦ ht.1.1⟩
  by_cases hne : (layerSet Q h y).Nonempty
  · rw [layerCut]
    simp only [hne, ↓reduceIte]
    refine ⟨⟨le_csInf hne fun t ht ↦ ht.1.1, ?_⟩, ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hne
      exact (csInf_le hbdd ht).trans ht.1.2
    · intro t ht hlt
      obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hne hlt
      exact hs.2.trans_le (hQ hs.1 ht hst.le)
    · intro t ht hlt
      by_contra hc
      push Not at hc
      exact absurd (csInf_le hbdd ⟨ht, hc⟩) (not_le.mpr hlt)
  · rw [layerCut]
    simp only [hne, ↓reduceIte]
    refine ⟨⟨hh, le_rfl⟩, fun t ht hlt ↦ absurd ht.2 (not_le.mpr hlt), fun t ht _ ↦ ?_⟩
    by_contra hc
    push Not at hc
    exact hne ⟨t, ht, hc⟩

/-- **Layer-cake summation by parts.** For `g` integrable on `[0, h]` with total integral
zero and `Q` nondecreasing on the line,
`∫₀ʰ g Q = ∫_{(Q 0, Q h]} (∫_{c(y)}^h g) dy`, where `c(y)` is `layerCut Q h y`. -/
theorem integral_mul_monotone_eq {g Q : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hg : IntervalIntegrable g volume 0 h) (hQ : Monotone Q) (htot : ∫ t in 0..h, g t = 0) :
    ∫ t in 0..h, g t * Q t = ∫ y in Ioc (Q 0) (Q h), ∫ t in layerCut Q h y..h, g t := by
  have hgi : Integrable g (volume.restrict (Ioc 0 h)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).mp hg
  let E : Set (ℝ × ℝ) := {p | p.2 < Q p.1}
  have hE : MeasurableSet E := measurableSet_lt measurable_snd (hQ.measurable.comp measurable_fst)
  let F : ℝ → ℝ → ℝ := fun t y ↦ E.indicator (fun p ↦ g p.1) (t, y)
  have hU : Function.uncurry F = E.indicator (fun p ↦ g p.1) := rfl
  have hFi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc 0 h)).prod (volume.restrict (Ioc (Q 0) (Q h)))) := by
    have hdom := hgi.mul_prod (integrable_const (μ := volume.restrict (Ioc (Q 0) (Q h))) (1 : ℝ))
    rw [hU]
    refine hdom.mono ((hgi.aestronglyMeasurable.comp_fst).indicator hE) (ae_of_all _ fun z ↦ ?_)
    rw [mul_one]
    exact norm_indicator_le_norm_self _ _
  have hswap := integral_integral_swap hFi
  -- inner integrals over levels
  have hL : ∀ t ∈ Ioc 0 h, ∫ y in Ioc (Q 0) (Q h), F t y = (Q t - Q 0) * g t := by
    intro t ht
    have hQt0 : Q 0 ≤ Q t := hQ ht.1.le
    have hQth : Q t ≤ Q h := hQ ht.2
    have e : (fun y ↦ F t y) = (Iio (Q t)).indicator (fun _ ↦ g t) := by
      funext y
      by_cases hy : y < Q t
      · have h1 : (t, y) ∈ E := hy
        simp [F, h1, hy]
      · have h1 : (t, y) ∉ E := hy
        simp [F, h1, hy]
    rw [e, setIntegral_indicator measurableSet_Iio, setIntegral_const]
    have hs : Ioc (Q 0) (Q h) ∩ Iio (Q t) = Ioo (Q 0) (Q t) := by
      ext y
      simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      exact ⟨fun hy ↦ ⟨hy.1.1, hy.2⟩, fun hy ↦ ⟨⟨hy.1, by linarith [hy.2]⟩, hy.2⟩⟩
    rw [hs, Real.volume_real_Ioo_of_le hQt0, smul_eq_mul]
  -- inner integrals over reports
  have hR : ∀ y, ∫ t in Ioc 0 h, F t y = ∫ t in layerCut Q h y..h, g t := by
    intro y
    obtain ⟨hc, hgt, hlt⟩ := layerCut_spec hh (hQ.monotoneOn _) y
    set c := layerCut Q h y
    have e : (fun t ↦ F t y) =ᵐ[volume.restrict (Ioc 0 h)] (Ioi c).indicator g := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (Measure.ae_ne volume c)] with t ht htc
      have htI : t ∈ Icc 0 h := Ioc_subset_Icc_self ht
      rcases lt_or_gt_of_ne htc with h1 | h1
      · have h2 : (t, y) ∉ E := not_lt.mpr (hlt t htI h1)
        have h3 : t ∉ Ioi c := not_lt.mpr h1.le
        simp [F, h2, h3]
      · have h2 : (t, y) ∈ E := hgt t htI h1
        have h3 : t ∈ Ioi c := h1
        simp [F, h2, h3]
    rw [integral_congr_ae e, setIntegral_indicator measurableSet_Ioi,
      intervalIntegral.integral_of_le hc.2]
    congr 2
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
    exact ⟨fun ht ↦ ⟨ht.2, ht.1.2⟩, fun ht ↦ ⟨⟨hc.1.trans_lt ht.1, ht.2⟩, ht.1⟩⟩
  -- assemble
  have hQg : Integrable (fun t ↦ Q t * g t) (volume.restrict (Ioc 0 h)) := by
    refine hgi.bdd_mul hQ.measurable.aestronglyMeasurable (c := max |Q 0| |Q h|) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact abs_le_max_abs_abs (hQ ht.1.le) (hQ ht.2)
  have hLHS : ∫ t in Ioc 0 h, ∫ y in Ioc (Q 0) (Q h), F t y = ∫ t in 0..h, g t * Q t := by
    rw [setIntegral_congr_fun measurableSet_Ioc hL]
    have e : (fun t ↦ (Q t - Q 0) * g t) = fun t ↦ Q t * g t - Q 0 * g t := by
      funext t; ring
    have htot' : ∫ a in Ioc 0 h, g a = 0 := by
      rw [← intervalIntegral.integral_of_le hh]; exact htot
    rw [e, integral_sub hQg (hgi.const_mul (Q 0)), integral_const_mul, htot', mul_zero,
      sub_zero, intervalIntegral.integral_of_le hh]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ mul_comm _ _
  rw [← hLHS, hswap]
  exact integral_congr_ae (Eventually.of_forall hR)

/-! ### The ironing inequality -/

variable {f bar : ℝ → ℝ} {h : ℝ} {hf : ∫ t in 0..h, f t = 1}

/-- Clamping to `[0, h]` turns a function monotone on `[0, h]` into a monotone function. -/
private theorem monotone_clamp {Q : ℝ → ℝ} (hh : 0 ≤ h) (hQ : MonotoneOn Q (Icc 0 h)) :
    Monotone fun t ↦ Q (projIcc 0 h hh t) := fun x y hxy ↦
  hQ (projIcc 0 h hh x).2 (projIcc 0 h hh y).2 (monotone_projIcc hh hxy)

private theorem clamp_eq {Q : ℝ → ℝ} (hh : 0 ≤ h) {t : ℝ} (ht : t ∈ Icc 0 h) :
    Q (projIcc 0 h hh t) = Q t := by
  rw [projIcc_of_mem hh ht]

/-- The layer cut reads `Q` only on `[0, h]`, so clamping the report does not change it. -/
private theorem layerCut_clamp {Q : ℝ → ℝ} (hh : 0 ≤ h) (y : ℝ) :
    layerCut (fun t ↦ Q (projIcc 0 h hh t)) h y = layerCut Q h y := by
  have hs : layerSet (fun t ↦ Q (projIcc 0 h hh t)) h y = layerSet Q h y := by
    ext t
    exact and_congr_right fun ht ↦ by simp only [clamp_eq (Q := Q) hh ht]
  unfold layerCut
  rw [hs]

/-- A function nondecreasing on `[0, h]` times an integrable function is integrable. -/
private theorem intervalIntegrable_mul_of_monotoneOn {u Q : ℝ → ℝ} (hh : 0 ≤ h)
    (hu : IntervalIntegrable u volume 0 h) (hQ : MonotoneOn Q (Icc 0 h)) :
    IntervalIntegrable (fun t ↦ Q t * u t) volume 0 h := by
  have hm := monotone_clamp hh hQ
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh] at hu ⊢
  have hi : Integrable (fun t ↦ Q (projIcc 0 h hh t) * u t) (volume.restrict (Ioc 0 h)) := by
    refine hu.bdd_mul hm.measurable.aestronglyMeasurable (c := max |Q 0| |Q h|)
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_le_max_abs_abs (hQ ⟨le_rfl, hh⟩ (projIcc 0 h hh t).2 (projIcc 0 h hh t).2.1)
      (hQ (projIcc 0 h hh t).2 ⟨hh, le_rfl⟩ (projIcc 0 h hh t).2.2)
  exact IntegrableOn.congr_fun hi (fun t ht ↦ by
    simp only [clamp_eq hh (Ioc_subset_Icc_self ht)]) measurableSet_Ioc

namespace IsIronedVirtualValue

/-- The gap between the ironed and ordinary tails as one integral. -/
theorem integral_sub_eq (H : IsIronedVirtualValue f h hf bar) {v : ℝ} (hv : v ∈ Icc 0 h) :
    ∫ t in v..h, (bar t * f t - virtualValue f 0 h hf t * f t) =
      virtualTail f bar v h - virtualTail f (virtualValue f 0 h hf) v h := by
  have hbar := H.intervalIntegrable_mul_density
  have hφ := intervalIntegrable_virtualValue_mul (hf := hf) H.support_pos.le H.density_pos
  have hv' : uIcc v h ⊆ uIcc 0 h := by
    rw [uIcc_of_le hv.2, uIcc_of_le H.support_pos.le]
    exact Icc_subset_Icc_left hv.1
  exact intervalIntegral.integral_sub (hbar.mono_set hv') (hφ.mono_set hv')

/-- **The ironing gap in layer-cake form**, the tail form of Myerson's integration by parts
(6.9). For `Q` nondecreasing on `[0, h]`, `∫ bar Q f - ∫ φ Q f` is the integral over levels
`y ∈ (Q 0, Q h]` of the tail integral of `(bar - φ) f` from the cut `layerCut Q h y`. -/
theorem integral_sub_eq_layer (H : IsIronedVirtualValue f h hf bar) {Q : ℝ → ℝ}
    (hQ : MonotoneOn Q (Icc 0 h)) :
    (∫ t in 0..h, bar t * Q t * f t) - ∫ t in 0..h, virtualValue f 0 h hf t * Q t * f t =
      ∫ y in Ioc (Q 0) (Q h), ∫ t in layerCut Q h y..h,
        (bar t * f t - virtualValue f 0 h hf t * f t) := by
  have hh := H.support_pos.le
  have hbar := H.intervalIntegrable_mul_density
  have hφ := intervalIntegrable_virtualValue_mul (hf := hf) hh H.density_pos
  have htot : ∫ t in 0..h, (bar t * f t - virtualValue f 0 h hf t * f t) = 0 := by
    rw [H.integral_sub_eq ⟨le_rfl, hh⟩, H.total_eq, sub_self]
  have hcore := integral_mul_monotone_eq hh (hbar.sub hφ) (monotone_clamp hh hQ) htot
  rw [clamp_eq (Q := Q) hh ⟨le_rfl, hh⟩, clamp_eq (Q := Q) hh ⟨hh, le_rfl⟩] at hcore
  simp only [layerCut_clamp hh] at hcore
  rw [← hcore]
  have i1 := intervalIntegrable_mul_of_monotoneOn hh hbar hQ
  have i2 := intervalIntegrable_mul_of_monotoneOn hh hφ hQ
  have e1 : ∫ t in 0..h, bar t * Q t * f t = ∫ t in 0..h, Q t * (bar t * f t) :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  have e2 : ∫ t in 0..h, virtualValue f 0 h hf t * Q t * f t =
      ∫ t in 0..h, Q t * (virtualValue f 0 h hf t * f t) :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [e1, e2, ← intervalIntegral.integral_sub i1 i2]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hh] at ht
  simp only [clamp_eq hh ht]
  ring

/-- **Ironing inequality** (Myerson 1981, (6.12), tail form). For an allocation nondecreasing on
`[0, h]`, the expected virtual surplus is at most the expected ironed virtual surplus. -/
theorem integral_virtualValue_mul_le (H : IsIronedVirtualValue f h hf bar) {Q : ℝ → ℝ}
    (hQ : MonotoneOn Q (Icc 0 h)) :
    ∫ t in 0..h, virtualValue f 0 h hf t * Q t * f t ≤ ∫ t in 0..h, bar t * Q t * f t := by
  have hh := H.support_pos.le
  have hlay := H.integral_sub_eq_layer hQ
  have : 0 ≤ ∫ y in Ioc (Q 0) (Q h), ∫ t in layerCut Q h y..h,
      (bar t * f t - virtualValue f 0 h hf t * f t) := by
    refine setIntegral_nonneg measurableSet_Ioc fun y _ ↦ ?_
    have hc := (layerCut_spec hh hQ y).1
    rw [H.integral_sub_eq hc]
    exact sub_nonneg.mpr (H.tail_le _ hc)
  linarith

/-- **Equality under pooling** (Myerson 1981, (6.13), tail form). If the allocation is
nondecreasing on `[0, h]` and locally constant (relative to `[0, h]`) at every point where the
tail inequality of `bar` is strict, the expected virtual surplus equals the expected ironed
virtual surplus. -/
theorem integral_virtualValue_mul_eq (H : IsIronedVirtualValue f h hf bar) {Q : ℝ → ℝ}
    (hQ : MonotoneOn Q (Icc 0 h))
    (hpool : ∀ v ∈ Icc 0 h, virtualTail f (virtualValue f 0 h hf) v h < virtualTail f bar v h →
      ∃ ε > 0, ∀ t ∈ Icc 0 h, |t - v| < ε → Q t = Q v) :
    ∫ t in 0..h, virtualValue f 0 h hf t * Q t * f t = ∫ t in 0..h, bar t * Q t * f t := by
  have hh := H.support_pos.le
  have hlay := H.integral_sub_eq_layer hQ
  have hzero : ∫ y in Ioc (Q 0) (Q h), ∫ t in layerCut Q h y..h,
      (bar t * f t - virtualValue f 0 h hf t * f t) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (0 : ℝ)) ?_, integral_zero]
    intro y _
    obtain ⟨hc, hgt, hlt⟩ := layerCut_spec hh hQ y
    set c := layerCut Q h y
    simp only
    rw [H.integral_sub_eq hc]
    by_contra hne
    have hgap : virtualTail f (virtualValue f 0 h hf) c h < virtualTail f bar c h :=
      lt_of_le_of_ne (H.tail_le c hc) (fun he ↦ hne (by rw [he, sub_self]))
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, H.total_eq] at hgap
      exact lt_irrefl _ hgap
    have hch : c ≠ h := by
      intro h1
      rw [h1] at hgap
      simp [virtualTail] at hgap
    have hcpos : 0 < c := lt_of_le_of_ne hc.1 (Ne.symm hc0)
    have hclt : c < h := lt_of_le_of_ne hc.2 hch
    obtain ⟨ε, hε, hloc⟩ := hpool c hc hgap
    set δ := min (ε / 2) (min (c / 2) ((h - c) / 2))
    have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
    have hδc : δ ≤ c / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδh : δ ≤ (h - c) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have ht1 : c + δ ∈ Icc 0 h := ⟨by linarith, by linarith⟩
    have ht0 : c - δ ∈ Icc 0 h := ⟨by linarith, by linarith⟩
    have hq1 := hgt (c + δ) ht1 (by linarith)
    have hq0 := hlt (c - δ) ht0 (by linarith)
    have e1 := hloc (c + δ) ht1 (by rw [add_sub_cancel_left, abs_of_pos hδ]; exact hδε)
    have e0 := hloc (c - δ) ht0 (by
      rw [show c - δ - c = -δ by ring, abs_neg, abs_of_pos hδ]; exact hδε)
    linarith
  linarith

/-! ### Revenue -/

/-- **Ironed revenue bound.** For a continuous density, an incentive-compatible mechanism
earns at most the expected ironed virtual surplus minus the lowest type's utility. -/
theorem integral_payment_mul_density_le_ironed (H : IsIronedVirtualValue f h hf bar)
    (hfc : ContinuousOn f (Icc 0 h)) {Q P : ℝ → ℝ} (hIC : IsIncentiveCompatibleOn Q P 0 h) :
    ∫ t in 0..h, P t * f t ≤ (∫ t in 0..h, bar t * Q t * f t) - truthfulUtility Q P 0 := by
  rw [integral_payment_mul_density H.support_pos hfc H.density_pos hf hIC]
  linarith [H.integral_virtualValue_mul_le hIC.allocation_monotoneOn]

/-- **Equality under pooling.** Under the hypotheses of `integral_payment_mul_density_le_ironed`, if
the allocation is locally constant at every strict-gap point, the bound is an equality; with
normalized lowest-type utility `U(0) = 0` the expected payment is the ironed virtual surplus. -/
theorem integral_payment_mul_density_eq (H : IsIronedVirtualValue f h hf bar)
    (hfc : ContinuousOn f (Icc 0 h)) {Q P : ℝ → ℝ} (hIC : IsIncentiveCompatibleOn Q P 0 h)
    (hpool : ∀ v ∈ Icc 0 h, virtualTail f (virtualValue f 0 h hf) v h < virtualTail f bar v h →
      ∃ ε > 0, ∀ t ∈ Icc 0 h, |t - v| < ε → Q t = Q v) :
    ∫ t in 0..h, P t * f t = (∫ t in 0..h, bar t * Q t * f t) - truthfulUtility Q P 0 := by
  rw [integral_payment_mul_density H.support_pos hfc H.density_pos hf hIC,
    H.integral_virtualValue_mul_eq hIC.allocation_monotoneOn hpool]

/-- **Single-bidder ironed bound.** An incentive-compatible, individually rational mechanism
with allocation probabilities in `[0, 1]` earns at most `∫ max(bar f, 0)`. -/
theorem integral_payment_mul_density_le_max (H : IsIronedVirtualValue f h hf bar)
    (hfc : ContinuousOn f (Icc 0 h)) {Q P : ℝ → ℝ} (hIC : IsIncentiveCompatibleOn Q P 0 h)
    (hQ : ∀ t ∈ Icc 0 h, Q t ∈ Icc (0 : ℝ) 1) (hU : 0 ≤ truthfulUtility Q P 0) :
    ∫ t in 0..h, P t * f t ≤ ∫ t in 0..h, max (bar t * f t) 0 := by
  have hh := H.support_pos.le
  have hbar := H.intervalIntegrable_mul_density
  refine (H.integral_payment_mul_density_le_ironed hfc hIC).trans ?_
  have hmax : IntervalIntegrable (fun t ↦ max (bar t * f t) 0) volume 0 h := by
    refine ((hbar.abs.add hbar).div_const 2).congr (fun t _ ↦ ?_)
    change (|bar t * f t| + bar t * f t) / 2 = max (bar t * f t) 0
    rcases le_total 0 (bar t * f t) with hx | hx
    · rw [abs_of_nonneg hx, max_eq_left hx]; ring
    · rw [abs_of_nonpos hx, max_eq_right hx]; ring
  have hi := intervalIntegrable_mul_of_monotoneOn hh hbar hIC.allocation_monotoneOn
  have hi' : IntervalIntegrable (fun t ↦ bar t * Q t * f t) volume 0 h :=
    hi.congr (fun t _ ↦ by ring)
  have hmono : ∫ t in 0..h, bar t * Q t * f t ≤ ∫ t in 0..h, max (bar t * f t) 0 := by
    refine intervalIntegral.integral_mono_on hh hi' hmax fun t ht ↦ ?_
    obtain ⟨hq0, hq1⟩ := hQ t ht
    rw [show bar t * Q t * f t = (bar t * f t) * Q t by ring]
    rcases le_total 0 (bar t * f t) with hx | hx
    · exact (mul_le_of_le_one_right hx hq1).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg hx hq0).trans (le_max_right _ _)
  linarith

/-- **Optimal posted price for one bidder under ironing.** Let `bar` be an ironed virtual
value that is nonpositive below `r ∈ [0, h]`, nonnegative above it, with no strict tail gap at
`r`. Then the posted price `r` earns at least as much as every incentive-compatible,
individually rational mechanism with allocation probabilities in `[0, 1]` (Myerson 1981, §6,
the one-bidder case stated after the proof of the theorem, seller value `0`). -/
theorem integral_payment_mul_density_le_postedPrice (H : IsIronedVirtualValue f h hf bar)
    (hfc : ContinuousOn f (Icc 0 h)) {r : ℝ} (hr : r ∈ Icc 0 h)
    (hneg : ∀ t ∈ Icc 0 h, t < r → bar t ≤ 0) (hpos : ∀ t ∈ Icc 0 h, r < t → 0 ≤ bar t)
    (hnogap : virtualTail f (virtualValue f 0 h hf) r h = virtualTail f bar r h)
    {Q P : ℝ → ℝ} (hIC : IsIncentiveCompatibleOn Q P 0 h)
    (hQ : ∀ t ∈ Icc 0 h, Q t ∈ Icc (0 : ℝ) 1) (hU : 0 ≤ truthfulUtility Q P 0) :
    ∫ t in 0..h, P t * f t ≤ ∫ t in 0..h, postedPricePayment r t * f t := by
  have hh := H.support_pos.le
  refine (H.integral_payment_mul_density_le_max hfc hIC hQ hU).trans_eq ?_
  have hpool : ∀ v ∈ Icc 0 h,
      virtualTail f (virtualValue f 0 h hf) v h < virtualTail f bar v h →
        ∃ ε > 0, ∀ t ∈ Icc 0 h, |t - v| < ε → postedPriceAlloc r t = postedPriceAlloc r v := by
    intro v _ hgap
    have hvr : v ≠ r := by
      rintro rfl
      rw [hnogap] at hgap
      exact lt_irrefl _ hgap
    refine ⟨|v - r|, abs_pos.mpr (sub_ne_zero.mpr hvr), fun t _ ht ↦ ?_⟩
    unfold postedPriceAlloc
    rcases lt_or_gt_of_ne hvr with hlt | hlt
    · rw [abs_of_neg (sub_neg.mpr hlt)] at ht
      have h1 : ¬ r < t := by linarith [(abs_lt.mp ht).2]
      simp only [h1, not_lt.mpr hlt.le, ↓reduceIte]
    · rw [abs_of_pos (sub_pos.mpr hlt)] at ht
      have h1 : r < t := by linarith [(abs_lt.mp ht).1]
      simp only [h1, hlt, ↓reduceIte]
  have heq := H.integral_payment_mul_density_eq hfc (isIncentiveCompatibleOn_postedPrice r 0 h)
    hpool
  have hU0 : truthfulUtility (postedPriceAlloc r) (postedPricePayment r) 0 = 0 := by
    simp [truthfulUtility, postedPricePayment, not_lt.mpr hr.1]
  rw [heq, hU0, sub_zero]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume r] with t htr ht
  rw [uIoc_of_le hh] at ht
  have htI : t ∈ Icc 0 h := Ioc_subset_Icc_self ht
  have hft := (H.density_pos t htI).le
  unfold postedPriceAlloc
  rcases lt_or_gt_of_ne htr with hlt | hlt
  · rw [ite_eq_right (not_lt.mpr hlt.le), max_eq_right (mul_nonpos_of_nonpos_of_nonneg
      (hneg t htI hlt) hft)]
    ring
  · rw [ite_eq_left hlt, max_eq_left (mul_nonneg (hpos t htI hlt) hft)]
    ring

end IsIronedVirtualValue

end MathlibExt.GameTheory.MechanismDesign.SingleParameter
