/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Physlib.Cosmology.FLRW.Distances
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Local redshift and the linear luminosity-distance law

## 1. Time coordinates near the observer

The scale factor of an FLRW model has a continuous first time derivative. At an expanding
observation event this gives a whole interval on which redshift decreases with emission time.
-/

namespace Cosmology.FLRW

open Filter Set Topology Time FriedmannEquation

variable (U : FLRW) {t₀ : Time}

private lemma mk_deriv (x : ℝ) : HasDerivAt (fun u : ℝ => (⟨u⟩ : Time)) 1 x := by
  have he : (fun u : ℝ => (⟨u⟩ : Time)) = fun u : ℝ => u • (1 : Time) := by
    funext u; ext; simp
  rw [he]
  simpa only [one_smul] using (hasDerivAt_id' x).smul_const (1 : Time)

private lemma scale_deriv (t : Time) (ht : t ∈ U.I) :
    HasDerivAt (fun u : ℝ => U.a ⟨u⟩) (∂ₜ U.a t) t.val := by
  rw [Time.deriv_eq]
  exact (U.differentiableOn_a.differentiableAt (U.isOpen_I.mem_nhds ht)).hasFDerivAt.comp_hasDerivAt
    t.val (mk_deriv t.val)

private lemma redshift_deriv (ht : t₀ ∈ U.I) :
    HasDerivAt (fun u : ℝ => U.redshift t₀ ⟨u⟩) (-hubbleConstant U.a t₀) t₀.val := by
  have ha := (U.a_pos t₀ ht).ne'
  have hd := ((hasDerivAt_const t₀.val (U.a t₀)).div (scale_deriv U t₀ ht) ha).sub_const 1
  convert hd using 1
  · rfl
  · unfold hubbleConstant
    change -(∂ₜ U.a t₀ / U.a t₀) = (0 * U.a t₀ - U.a t₀ * ∂ₜ U.a t₀) / U.a t₀ ^ 2
    field_simp
    ring

private lemma redshift_at_observer (ht : t₀ ∈ U.I) : U.redshift t₀ t₀ = 0 := by
  simp [redshift, (U.a_pos _ ht).ne']

private lemma values_left (t : Time) : Tendsto (fun u : Time => u.val) (𝓝[<] t) (𝓝[<] t.val) := by
  have hc : Continuous (fun u : Time => u.val) := Time.toRealCLM.continuous
  refine tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt.continuousWithinAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (Time.lt_def u t).mp hu

/-- **Local redshift coordinate.** In an FLRW model with positive Hubble constant at
`t₀` in its time interval, redshift tends to zero from above as emission time approaches
`t₀` from below, and is strictly decreasing on some interval `(t₁,t₀]`. Derived here
from the model's differentiability assumptions, with no third derivative required. -/
public lemma redshift_local (ht : t₀ ∈ U.I) (hH : 0 < hubbleConstant U.a t₀) :
    Tendsto (U.redshift t₀) (𝓝[<] t₀) (𝓝[>] 0) ∧
      ∃ t₁ < t₀, StrictAntiOn (U.redshift t₀) (Ioc t₁ t₀) := by
  have hp := U.a_pos t₀ ht
  have hd : 0 < ∂ₜ U.a t₀ := (div_pos_iff_of_pos_right hp).mp hH
  have hc := (U.differentiableOn_deriv_a.differentiableAt (U.isOpen_I.mem_nhds ht)).continuousAt
  have he : ∀ᶠ x : ℝ in 𝓝 t₀.val, (⟨x⟩ : Time) ∈ U.I ∧ 0 < ∂ₜ U.a ⟨x⟩ :=
    (mk_deriv t₀.val).continuousAt.eventually
      ((U.isOpen_I.eventually_mem ht).and (hc.eventually (lt_mem_nhds hd)))
  obtain ⟨l, r, ⟨hl, hr⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  have hm : StrictMonoOn (fun x : ℝ => U.a ⟨x⟩) (Ioo l r) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · exact fun x hx => (scale_deriv U ⟨x⟩ (hs hx).1).continuousAt.continuousWithinAt
    · intro x hx
      have hx' := hs (interior_subset hx)
      rw [(scale_deriv U ⟨x⟩ hx'.1).deriv]
      exact hx'.2
  let t₁ : Time := ⟨l⟩
  have hlt : t₁ < t₀ := (Time.lt_def _ _).mpr hl
  have hv {t : Time} (h : t ∈ Ioc t₁ t₀) : t.val ∈ Ioo l r :=
    ⟨(Time.lt_def _ _).mp h.1, lt_of_le_of_lt ((Time.le_def _ _).mp h.2) hr⟩
  have ha : StrictAntiOn (U.redshift t₀) (Ioc t₁ t₀) := by
    intro x hx y hy hxy
    have hxy' : U.a x < U.a y := hm (hv hx) (hv hy) ((Time.lt_def _ _).mp hxy)
    exact sub_lt_sub_right (div_lt_div_of_pos_left hp (U.a_pos x (hs (hv hx)).1) hxy') _
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩, t₁, hlt, ha⟩
  · have hz := (redshift_deriv U ht).continuousAt.tendsto.comp
      ((values_left t₀).mono_right nhdsWithin_le_nhds)
    rw [← redshift_at_observer U ht]
    exact hz
  · filter_upwards [(values_left t₀).eventually (Ioo_mem_nhdsLT hl)] with t h
    have ht' : t < t₀ := (Time.lt_def _ _).mpr h.2
    have hz := ha (show t ∈ Ioc t₁ t₀ from ⟨(Time.lt_def _ _).mpr h.1, ht'.le⟩)
      (right_mem_Ioc.mpr hlt) ht'
    rwa [redshift_at_observer U ht] at hz

/-!
## 2. Luminosity distance at the origin of the redshift scale

The transverse distance has unit derivative at zero in all three geometries. Taking a
ratio of slopes avoids any global assumption on the inverse of the scale factor.
-/

private lemma transverse_origin (g : SpatialGeometry) :
    g.S 0 = 0 ∧ HasDerivAt g.S 1 0 := by
  cases g with
  | Flat => exact ⟨rfl, hasDerivAt_id' 0⟩
  | Spherical k hk =>
    refine ⟨by simp [SpatialGeometry.S], ?_⟩
    have hd := ((Real.hasDerivAt_sin (0 / k)).comp 0
      ((hasDerivAt_id' (0 : ℝ)).div_const k)).const_mul k
    change HasDerivAt (fun y : ℝ => k * Real.sin (y / k)) 1 0
    simpa [Function.comp_def, hk.ne] using hd
  | Saddle k hk =>
    refine ⟨by simp [SpatialGeometry.S], ?_⟩
    have hd := ((Real.hasDerivAt_sinh (0 / k)).comp 0
      ((hasDerivAt_id' (0 : ℝ)).div_const k)).const_mul k
    change HasDerivAt (fun y : ℝ => k * Real.sinh (y / k)) 1 0
    simpa [Function.comp_def, hk.ne'] using hd

private lemma comoving_deriv (c : SpeedOfLight) (ht : t₀ ∈ U.I) :
    HasDerivAt (fun u : ℝ => U.comovingDistance c ⟨u⟩ t₀)
      ((c : ℝ) * (-(1 / U.a t₀))) t₀.val := by
  let f (x : ℝ) := 1 / U.a ⟨x⟩
  let s := (fun x : ℝ => (⟨x⟩ : Time)) ⁻¹' U.I
  have hs : IsOpen s := U.isOpen_I.preimage (continuous_iff_continuousAt.mpr
    fun x => (mk_deriv x).continuousAt)
  have hf (x : ℝ) (hx : x ∈ s) : ContinuousAt f x :=
    continuousAt_const.div (scale_deriv U ⟨x⟩ hx).continuousAt (U.a_pos ⟨x⟩ hx).ne'
  have hm : StronglyMeasurableAtFilter f (𝓝 t₀.val) :=
    ContinuousAt.stronglyMeasurableAtFilter hs hf t₀.val ht
  exact (intervalIntegral.integral_hasDerivAt_left IntervalIntegrable.refl hm
    (hf t₀.val ht)).const_mul (c : ℝ)

private lemma luminosity_deriv (c : SpeedOfLight) (ht : t₀ ∈ U.I) :
    HasDerivAt (fun u : ℝ => (1 + U.redshift t₀ ⟨u⟩) * U.a t₀ *
      U.transverseComovingDistance (U.comovingDistance c ⟨u⟩ t₀)) (-(c : ℝ)) t₀.val := by
  have hc : U.comovingDistance c t₀ t₀ = 0 := by simp [comovingDistance]
  have hs : HasDerivAt U.transverseComovingDistance 1 (U.comovingDistance c t₀ t₀) := by
    rw [hc]
    exact (transverse_origin U.geometry).2
  have hd := (((redshift_deriv U ht).const_add 1).mul_const (U.a t₀)).mul
    (hs.comp t₀.val (comoving_deriv U c ht))
  have hz : U.transverseComovingDistance 0 = 0 := (transverse_origin U.geometry).1
  have ha := (U.a_pos t₀ ht).ne'
  have ht' : (⟨t₀.val⟩ : Time) = t₀ := rfl
  simp only [Function.comp_def, ht', hc, hz, redshift_at_observer U ht, mul_zero,
    add_zero, one_mul, zero_add] at hd
  convert hd using 1
  field_simp

/-- **Linear luminosity-distance law.** Let `t₀` belong to the time interval of an
FLRW model with positive Hubble constant there. As emission time increases to `t₀`
from below, the ratio of luminosity distance `(1+z) a(t₀) S(χ)` to redshift tends
to the speed of light divided by the Hubble constant at `t₀`. Derived here for all
three spatial geometries from the first derivatives at the observation event. -/
public lemma luminosity_distance_div_redshift (c : SpeedOfLight) (ht : t₀ ∈ U.I)
    (hH : 0 < hubbleConstant U.a t₀) :
    Tendsto (fun t => (1 + U.redshift t₀ t) * U.a t₀ *
      U.transverseComovingDistance (U.comovingDistance c t t₀) / U.redshift t₀ t)
      (𝓝[<] t₀) (𝓝 ((c : ℝ) / hubbleConstant U.a t₀)) := by
  have hl := (hasDerivAt_iff_tendsto_slope_left_right.mp (luminosity_deriv U c ht)).1
  have hr := (hasDerivAt_iff_tendsto_slope_left_right.mp (redshift_deriv U ht)).1
  have he := (hl.div hr (neg_ne_zero.mpr hH.ne')).comp (values_left t₀)
  rw [neg_div_neg_eq] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hne : t.val - t₀.val ≠ 0 := sub_ne_zero.mpr ((Time.lt_def t t₀).mp ht').ne
  have hc : U.comovingDistance c t₀ t₀ = 0 := by simp [comovingDistance]
  have hz : U.transverseComovingDistance 0 = 0 := (transverse_origin U.geometry).1
  simp only [Function.comp_apply, Pi.div_apply, slope_def_field,
    show (⟨t₀.val⟩ : Time) = t₀ from rfl, redshift_at_observer U ht, hc, hz, mul_zero,
    sub_zero, div_div_div_cancel_right₀ hne]

end Cosmology.FLRW
