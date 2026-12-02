/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Domains.Biology.Ecology.FisherReproductiveValue

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-!
# Fisher's theorem on total reproductive value

Under the life-table assumptions `IsLifeTable l μ b ω r`, if `n(x, t)` is continuous on
`[0, ∞) × [0, ∞)`, solves `∂_t n + ∂_x n = -μ n` in characteristic form, and satisfies the birth
condition `n(0, t) = ∫_0^ω b(x) n(x, t) dx`, then the total reproductive value
`∫_0^ω n(x, t) v(x) dx` equals `exp (r * t)` times its value at `t = 0` for every `t ≥ 0`.

Sources: R. A. Fisher, *The Genetical Theory of Natural Selection*, Clarendon Press (1930),
ch. II, "Reproductive value", pp. 27–30.
-/

@[expose] public section

open Filter MeasureTheory Set Real
open scoped Topology
open Domains.Biology.Ecology.FisherReproductiveValue

namespace Domains.Biology.Ecology.FisherReproductiveValueTotalReproductiveValueEq

private lemma value_right_deriv {l μ b : ℝ → ℝ} {ω r : ℝ}
    (h : IsLifeTable l μ b ω r) (x : ℝ) (hx : 0 ≤ x) :
    HasDerivWithinAt (reproductiveValue l b r)
      ((μ x + r) * reproductiveValue l b r x - b x) (Ici 0) x := by
  have hv0 := (reproductiveValue_zero_and_hasDerivAt h).1
  rcases hx.eq_or_lt with heq | hpos
  · subst x
    let f (y : ℝ) : ℝ := exp (-(r * y)) * l y * b y
    have hlcont : ContinuousOn l (Ici 0) :=
      fun y hy => (h.hasDerivWithinAt_l y hy).continuousWithinAt
    have hfcont : ContinuousOn f (Ici 0) :=
      ((continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
        hlcont).mul h.continuousOn_b
    have hint : IntervalIntegrable f volume 0 ω :=
      (hfcont.mono (fun y (hy : y ∈ Icc 0 ω) => hy.1)).intervalIntegrable_of_Icc h.pos_omega.le
    have hmeas : StronglyMeasurableAtFilter f (𝓝[>] 0) :=
      ⟨Ioi 0, self_mem_nhdsWithin,
        (hfcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
    have htail : HasDerivWithinAt (fun y => ∫ z in y..ω, f z) (-f 0) (Ici 0) 0 :=
      intervalIntegral.integral_hasDerivWithinAt_left hint hmeas
        ((hfcont 0 le_rfl).mono Ioi_subset_Ici_self)
    have he : HasDerivWithinAt (fun y : ℝ => exp (r * y)) r (Ici 0) 0 := by
      simpa using (((hasDerivAt_id 0).const_mul r).exp).hasDerivWithinAt
    have hw : HasDerivWithinAt (fun y => exp (r * y) / l y)
        (r + μ 0) (Ici 0) 0 := by
      simpa [h.l_zero, Pi.div_apply] using!
        he.div (h.hasDerivWithinAt_l 0 le_rfl) (by simp [h.l_zero])
    have ht := hw.mul htail
    have hformula := reproductiveValue_eq_intervalIntegral (l := l) (b := b) (r := r)
      h.pos_omega.le h.b_eq_zero
    have htail0 : (∫ z in 0..ω, f z) = 1 := by
      simpa [h.l_zero, hv0, f] using hformula.symm
    rw [hv0, mul_one]
    refine HasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_
      ((eventually_lt_nhds h.pos_omega).filter_mono nhdsWithin_le_nhds |>.mono
        fun y hy => reproductiveValue_eq_intervalIntegral hy.le h.b_eq_zero) le_rfl
    simpa [f, h.l_zero, htail0, add_comm, sub_eq_add_neg, Pi.mul_apply] using! ht
  · simpa [hv0] using ((reproductiveValue_zero_and_hasDerivAt h).2 x hpos).hasDerivWithinAt

private lemma value_cutoff {l μ b : ℝ → ℝ} {ω r x : ℝ}
    (h : IsLifeTable l μ b ω r) (hx : ω ≤ x) : reproductiveValue l b r x = 0 := by
  rw [reproductiveValue]
  have hz : (∫ y in Ioi x, exp (-(r * y)) * l y * b y) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    rw [h.b_eq_zero y (hx.trans_lt hy), mul_zero]
  rw [hz, mul_zero]

private lemma characteristic_right_deriv {μ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hchar : ∀ x t, 0 ≤ x → 0 ≤ t →
      HasDerivWithinAt (fun s => n (x + s) (t + s)) (-(μ x * n x t)) (Ici 0) 0)
    (x t s : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    HasDerivWithinAt (fun u => n (x + u) (t + u))
      (-(μ (x + s) * n (x + s) (t + s))) (Ici s) s := by
  have hh := hchar (x + s) (t + s) (add_nonneg hx hs) (add_nonneg ht hs)
  have hg : HasDerivWithinAt (fun u : ℝ => u - s) 1 (Ici s) s :=
    ((hasDerivAt_id s).sub_const s).hasDerivWithinAt
  have hc := hh.comp_of_eq s hg (fun u hu => sub_nonneg.mpr hu) (by simp)
  convert hc using 1
  · ext u
    congr 1 <;> ring
  · simp

private lemma weighted_characteristic_right_deriv {l μ b : ℝ → ℝ} {ω r : ℝ}
    (h : IsLifeTable l μ b ω r) (n : ℝ → ℝ → ℝ)
    (hchar : ∀ x t, 0 ≤ x → 0 ≤ t →
      HasDerivWithinAt (fun s => n (x + s) (t + s)) (-(μ x * n x t)) (Ici 0) 0)
    (x t s : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    HasDerivWithinAt (fun u => n (x + u) (t + u) * reproductiveValue l b r (x + u))
      (r * (n (x + s) (t + s) * reproductiveValue l b r (x + s)) -
        b (x + s) * n (x + s) (t + s)) (Ici s) s := by
  have hn := characteristic_right_deriv hchar x t s hx ht hs
  have hv := (value_right_deriv h (x + s) (add_nonneg hx hs)).comp s
    ((hasDerivAt_id s).const_add x).hasDerivWithinAt
    (fun u (hu : u ∈ Ici s) => add_nonneg hx (hs.trans hu))
  convert hn.mul hv using 1
  · ext u
    rfl
  · simp only [Function.comp_def]
    ring

private lemma integral_right_deriv {F D : ℝ → ℝ → ℝ} {ω : ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc 0 1 ×ˢ Icc 0 ω))
    (hD : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (Icc 0 1 ×ˢ Icc 0 ω))
    (hd : ∀ s ∈ Ico 0 1, ∀ x ∈ Icc 0 ω,
      HasDerivWithinAt (fun u => F u x) (D s x) (Ici s) s) :
    HasDerivWithinAt (fun s => ∫ x in Icc 0 ω, F s x)
      (∫ x in Icc 0 ω, D 0 x) (Ici 0) 0 := by
  have hslice (s : ℝ) (hs : s ∈ Icc 0 1) : ContinuousOn (F s) (Icc 0 ω) :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨hs, hx⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hD.norm
  have hbound (s x : ℝ) (hs : s ∈ Icc 0 1) (hx : x ∈ Icc 0 ω) : ‖D s x‖ ≤ C :=
    hC ⟨(s, x), ⟨hs, hx⟩, rfl⟩
  have hnear : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with s hs hs1
    exact ⟨hs, hs1⟩
  have hlim : Tendsto (fun s => ∫ x in Icc 0 ω, slope (fun u => F u x) 0 s)
      (𝓝[>] 0) (𝓝 (∫ x in Icc 0 ω, D 0 x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · filter_upwards [hnear] with s hs
      simpa only [slope_def_field, sub_zero, Pi.sub_apply] using
        (((hslice s ⟨hs.1.le, hs.2.le⟩).sub
          (hslice 0 ⟨le_rfl, zero_le_one⟩)).div_const s).aestronglyMeasurable measurableSet_Icc
    · filter_upwards [hnear] with s hs
      apply (ae_restrict_mem measurableSet_Icc).mono
      intro x hx
      have hc : ContinuousOn (fun u => F u x) (Icc 0 s) :=
        hF.comp (continuousOn_id.prodMk continuousOn_const)
          (fun u hu => ⟨⟨hu.1, hu.2.trans hs.2.le⟩, hx⟩)
      have hb := norm_image_sub_le_of_norm_deriv_right_le_segment hc
        (fun u hu => hd u ⟨hu.1, hu.2.trans hs.2⟩ x hx)
        (fun u hu => hbound u x ⟨hu.1, hu.2.le.trans hs.2.le⟩ hx) s ⟨hs.1.le, le_rfl⟩
      rw [slope_def_field, sub_zero, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs.1]
      exact (div_le_iff₀ hs.1).2 (by simpa using hb)
    · exact integrableOn_const (measure_Icc_lt_top.ne)
    · apply (ae_restrict_mem measurableSet_Icc).mono
      intro x hx
      have hh := hasDerivWithinAt_iff_tendsto_slope.mp (hd 0 ⟨le_rfl, zero_lt_one⟩ x hx)
      simpa only [Ici_sdiff_left] using hh
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  apply hlim.congr'
  filter_upwards [hnear] with s hs
  rw [slope_def_field, sub_zero]
  simp_rw [slope_def_field, sub_zero]
  rw [integral_div, integral_sub
    ((hslice s ⟨hs.1.le, hs.2.le⟩).integrableOn_Icc)
    ((hslice 0 ⟨le_rfl, zero_le_one⟩).integrableOn_Icc)]

private lemma shrinking_integral_right_deriv {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1)) :
    HasDerivWithinAt (fun s => ∫ x in Icc 0 s, F x s) (F 0 0) (Ici 0) 0 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hF.norm
  have hnear : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with s hs hs1
    exact ⟨hs, hs1⟩
  have hlim : Tendsto (fun s => ∫ u in Icc 0 1, F (s * u) s) (𝓝[>] 0) (𝓝 (F 0 0)) := by
    have hh : Tendsto (fun s => ∫ u in Icc 0 1, F (s * u) s) (𝓝[>] 0)
        (𝓝 (∫ u in Icc (0 : ℝ) 1, F 0 0)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      · filter_upwards [hnear] with s hs
        apply ContinuousOn.aestronglyMeasurable _ measurableSet_Icc
        exact hF.comp ((continuousOn_const.mul continuousOn_id).prodMk continuousOn_const)
          (fun u hu => ⟨⟨mul_nonneg hs.1.le hu.1,
            (mul_le_mul_of_nonneg_left hu.2 hs.1.le).trans (by simpa using hs.2.le)⟩,
            ⟨hs.1.le, hs.2.le⟩⟩)
      · filter_upwards [hnear] with s hs
        apply (ae_restrict_mem measurableSet_Icc).mono
        intro u hu
        exact hC ⟨(s * u, s), ⟨⟨mul_nonneg hs.1.le hu.1,
          (mul_le_mul_of_nonneg_left hu.2 hs.1.le).trans (by simpa using hs.2.le)⟩,
          ⟨hs.1.le, hs.2.le⟩⟩, rfl⟩
      · exact integrableOn_const (measure_Icc_lt_top.ne)
      · apply (ae_restrict_mem measurableSet_Icc).mono
        intro u hu
        have hp : Tendsto (fun s : ℝ => (s * u, s)) (𝓝[>] 0) (𝓝[Icc 0 1 ×ˢ Icc 0 1] (0, 0)) := by
          apply tendsto_nhdsWithin_iff.mpr
          constructor
          · simpa using
              ((continuous_id.mul (continuous_const : Continuous (fun _ : ℝ => u))).prodMk
                continuous_id).continuousAt (x := 0)
                |>.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [hnear] with s hs
            exact ⟨⟨mul_nonneg hs.1.le hu.1,
              (mul_le_mul_of_nonneg_left hu.2 hs.1.le).trans (by simpa using hs.2.le)⟩,
              ⟨hs.1.le, hs.2.le⟩⟩
        simpa [Function.comp_def] using
          (hF (0, 0) ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩).tendsto.comp hp
    simpa using hh
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  apply hlim.congr'
  filter_upwards [hnear] with s hs
  have hscale := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (fun x => F x s) hs.1.ne'
  simp only [slope_def_field, sub_zero, Icc_self, integral_singleton, measureReal_def,
    measure_singleton, ENNReal.toReal_zero, zero_smul]
  simp only [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le hs.1.le, ← intervalIntegral.integral_of_le zero_le_one]
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hscale

private lemma integral_continuousOn {F : ℝ → ℝ → ℝ} {A ω : ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc 0 A ×ˢ Icc 0 ω)) :
    ContinuousOn (fun s => ∫ x in Icc 0 ω, F s x) (Icc 0 A) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hF.norm
  apply continuousOn_of_dominated (bound := fun _ => C)
  · intro s hs
    exact (hF.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx => ⟨hs, hx⟩)).aestronglyMeasurable measurableSet_Icc
  · intro s hs
    exact (ae_restrict_mem measurableSet_Icc).mono
      (fun x hx => hC ⟨(s, x), ⟨hs, hx⟩, rfl⟩)
  · exact integrableOn_const (measure_Icc_lt_top.ne)
  · apply (ae_restrict_mem measurableSet_Icc).mono
    intro x hx
    exact hF.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hx⟩)

private lemma shift_integral_eq {F : ℝ → ℝ} {ω s : ℝ}
    (hω : 0 ≤ ω) (hs : 0 ≤ s) (hF : ContinuousOn F (Ici 0))
    (hzero : ∀ x, ω ≤ x → F x = 0) :
    (∫ x in Icc 0 s, F x) + (∫ x in Icc 0 ω, F (x + s)) = ∫ x in Icc 0 ω, F x := by
  have hi (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable F volume a b :=
    (hF.mono (fun x (hx : x ∈ uIcc a b) => (le_min ha hb).trans hx.1)).intervalIntegrable
  have hz : (∫ x in ω..ω + s, F x) = 0 := by
    calc
      _ = ∫ x in ω..ω + s, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (le_add_of_nonneg_right hs)] at hx
        exact hzero x hx.1
      _ = 0 := by simp
  simp only [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le hs, ← intervalIntegral.integral_of_le hω,
    ← intervalIntegral.integral_of_le hω, intervalIntegral.integral_comp_add_right]
  simp only [zero_add]
  rw [intervalIntegral.integral_add_adjacent_intervals (hi 0 s le_rfl hs)
    (hi s (ω + s) hs (add_nonneg hω hs))]
  have ha := intervalIntegral.integral_add_adjacent_intervals (hi 0 ω le_rfl hω)
    (hi ω (ω + s) hω (add_nonneg hω hs))
  simpa [hz] using ha.symm

private lemma population_balance {l μ b : ℝ → ℝ} {ω r : ℝ}
    (h : IsLifeTable l μ b ω r) (n : ℝ → ℝ → ℝ)
    (hn : ContinuousOn (fun p : ℝ × ℝ => n p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hchar : ∀ x t, 0 ≤ x → 0 ≤ t →
      HasDerivWithinAt (fun s => n (x + s) (t + s)) (-(μ x * n x t)) (Ici 0) 0)
    (hbirth : ∀ t, 0 ≤ t → n 0 t = ∫ x in Icc 0 ω, b x * n x t)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => ∫ x in Icc 0 ω, n x (t + s) * reproductiveValue l b r x)
      (r * ∫ x in Icc 0 ω, n x t * reproductiveValue l b r x) (Ici 0) 0 := by
  let v := reproductiveValue l b r
  have hv : ContinuousOn v (Ici 0) :=
    fun x hx => (value_right_deriv h x hx).continuousWithinAt
  have hW : ContinuousOn (fun p : ℝ × ℝ => n p.1 p.2 * v p.1) (Ici 0 ×ˢ Ici 0) :=
    hn.mul (hv.comp continuousOn_fst (fun p hp => hp.1))
  have hn0 : ContinuousOn (fun x => n x t) (Ici 0) :=
    hn.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, ht⟩)
  have hwt : ContinuousOn (fun x => n x t * v x) (Ici 0) := hn0.mul hv
  have hbt : ContinuousOn (fun x => b x * n x t) (Ici 0) := h.continuousOn_b.mul hn0
  have hshift : ContinuousOn (fun p : ℝ × ℝ => n (p.2 + p.1) (t + p.1) * v (p.2 + p.1))
      (Icc 0 1 ×ˢ Icc 0 ω) :=
    hW.comp ((continuousOn_snd.add continuousOn_fst).prodMk
      (continuousOn_const.add continuousOn_fst))
      (fun p hp => ⟨add_nonneg hp.2.1 hp.1.1, add_nonneg ht hp.1.1⟩)
  have hns : ContinuousOn (fun p : ℝ × ℝ => n (p.2 + p.1) (t + p.1))
      (Icc 0 1 ×ˢ Icc 0 ω) :=
    hn.comp ((continuousOn_snd.add continuousOn_fst).prodMk
      (continuousOn_const.add continuousOn_fst))
      (fun p hp => ⟨add_nonneg hp.2.1 hp.1.1, add_nonneg ht hp.1.1⟩)
  have hbs : ContinuousOn (fun p : ℝ × ℝ => b (p.2 + p.1)) (Icc 0 1 ×ˢ Icc 0 ω) :=
    h.continuousOn_b.comp (continuousOn_snd.add continuousOn_fst)
      (fun p hp => add_nonneg hp.2.1 hp.1.1)
  have hd := integral_right_deriv hshift ((continuousOn_const.mul hshift).sub (hbs.mul hns))
    (fun s hs x hx => weighted_characteristic_right_deriv h n hchar x t s hx.1 ht hs.1)
  have hd' : HasDerivWithinAt
      (fun s => ∫ x in Icc 0 ω, n (x + s) (t + s) * v (x + s))
      (r * (∫ x in Icc 0 ω, n x t * v x) - n 0 t) (Ici 0) 0 := by
    convert hd using 1
    simp only [add_zero]
    rw [integral_sub ((hwt.mono (fun x (hx : x ∈ Icc 0 ω) => hx.1)).integrableOn_Icc.const_mul r)
      ((hbt.mono (fun x (hx : x ∈ Icc 0 ω) => hx.1)).integrableOn_Icc),
      integral_const_mul, hbirth t ht]
  have hnew : ContinuousOn (fun p : ℝ × ℝ => n p.1 (t + p.2) * v p.1)
      (Icc 0 1 ×ˢ Icc 0 1) :=
    hW.comp (continuousOn_fst.prodMk (continuousOn_const.add continuousOn_snd))
      (fun p hp => ⟨hp.1.1, add_nonneg ht hp.2.1⟩)
  have hb := shrinking_integral_right_deriv (F := fun x s => n x (t + s) * v x) hnew
  have hb' : HasDerivWithinAt (fun s => ∫ x in Icc 0 s, n x (t + s) * v x)
      (n 0 t) (Ici 0) 0 := by
    simpa [v, (reproductiveValue_zero_and_hasDerivAt h).1] using hb
  have hh : HasDerivWithinAt
      (fun s => (∫ x in Icc 0 s, n x (t + s) * v x) +
        ∫ x in Icc 0 ω, n (x + s) (t + s) * v (x + s))
      (r * ∫ x in Icc 0 ω, n x t * v x) (Ici 0) 0 := by
    convert hb'.add hd' using 1
    ring
  apply hh.congr_of_eventuallyEq_of_mem _ le_rfl
  filter_upwards [self_mem_nhdsWithin] with s hs
  symm
  apply shift_integral_eq h.pos_omega.le hs
  · exact hW.comp (continuousOn_id.prodMk continuousOn_const)
      (fun x hx => ⟨hx, add_nonneg ht hs⟩)
  · intro x hx
    simp [v, value_cutoff h hx]

/-- **Fisher's theorem on total reproductive value** (Fisher 1930, ch. II). Under the continuous
life-table assumptions `IsLifeTable l μ b ω r`, let `n(x, t)` be continuous on `[0, ∞) × [0, ∞)`,
solve `∂_t n + ∂_x n = -μ n` in characteristic form, and satisfy the birth condition
`n(0, t) = ∫_0^ω b(x) n(x, t) dx`. Then for every `t ≥ 0`,
`∫_0^ω n(x, t) v(x) dx = e^{rt} ∫_0^ω n(x, 0) v(x) dx` for every such solution `n` (note that
continuity and the birth condition at `t = 0` require `n(0, 0) = ∫_0^ω b(x) n(x, 0) dx`).

Source: Fisher (1930), ch. II, "Reproductive value", pp. 27–30. -/
public theorem totalReproductiveValue_eq {l μ b : ℝ → ℝ} {ω r : ℝ}
    (h : IsLifeTable l μ b ω r) (n : ℝ → ℝ → ℝ)
    (hn : ContinuousOn (fun p : ℝ × ℝ => n p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hchar : ∀ x t, 0 ≤ x → 0 ≤ t →
      HasDerivWithinAt (fun s => n (x + s) (t + s)) (-(μ x * n x t)) (Ici 0) 0)
    (hbirth : ∀ t, 0 ≤ t → n 0 t = ∫ x in Icc 0 ω, b x * n x t) (t : ℝ) (ht : 0 ≤ t) :
    ∫ x in Icc 0 ω, n x t * reproductiveValue l b r x =
      exp (r * t) * ∫ x in Icc 0 ω, n x 0 * reproductiveValue l b r x
    := by
  let v := reproductiveValue l b r
  let V (s : ℝ) := ∫ x in Icc 0 ω, n x s * v x
  have hv : ContinuousOn v (Ici 0) :=
    fun x hx => (value_right_deriv h x hx).continuousWithinAt
  have hW : ContinuousOn (fun p : ℝ × ℝ => n p.2 p.1 * v p.2) (Icc 0 t ×ˢ Icc 0 ω) :=
    (hn.comp (continuousOn_snd.prodMk continuousOn_fst)
      (fun p (hp : p ∈ Icc 0 t ×ˢ Icc 0 ω) => ⟨hp.2.1, hp.1.1⟩)).mul
      (hv.comp continuousOn_snd (fun p hp => hp.2.1))
  have hV : ContinuousOn V (Icc 0 t) := integral_continuousOn hW
  have hconst : ContinuousOn (fun s => exp (-(r * s)) * V s) (Icc 0 t) :=
    (continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul hV
  have hd : ∀ s ∈ Ico 0 t,
      HasDerivWithinAt (fun u => exp (-(r * u)) * V u) 0 (Ici s) s := by
    intro s hs
    have hh : HasDerivWithinAt (fun u => V (s + u)) (r * V s) (Ici 0) 0 :=
      population_balance h n hn hchar hbirth s hs.1
    have hg : HasDerivWithinAt (fun u : ℝ => u - s) 1 (Ici s) s :=
      ((hasDerivAt_id s).sub_const s).hasDerivWithinAt
    have hVd : HasDerivWithinAt V (r * V s) (Ici s) s := by
      convert hh.comp_of_eq s hg (fun u hu => sub_nonneg.mpr hu) (by simp) using 1
      · ext u
        congr 1
        ring
      · simp
    have he : HasDerivWithinAt (fun u : ℝ => exp (-(r * u)))
        (exp (-(r * s)) * (-r)) (Ici s) s := by
      simpa using (((hasDerivAt_id s).const_mul r).neg.exp).hasDerivWithinAt
    convert he.mul hVd using 1
    ring
  have heq := constant_of_has_deriv_right_zero hconst hd t ⟨ht, le_rfl⟩
  have heq' : exp (-(r * t)) * V t = V 0 := by simpa using heq
  change V t = exp (r * t) * V 0
  calc
    V t = exp (r * t) * (exp (-(r * t)) * V t) := by
      rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    _ = exp (r * t) * V 0 := by rw [heq']

end Domains.Biology.Ecology.FisherReproductiveValueTotalReproductiveValueEq
