/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Strong concentration of exponential tilts on a plateau

For a nonnegative gap `g`, damping by `exp (-t * g)` singles out the zero level of `g`.
The underlying measure need not be finite. Positivity of the *integrated* weight on the
plateau permits normalization, without a uniform lower bound on positive gaps.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace MeasureTheory.ExponentialPlateau

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {g w : α → ℝ}

/-- For a measurable gap nonnegative almost everywhere, damping an integrable real weight by
`exp (-g max(t,0))` gives an integrable function at every real time.
Sources: Busse, Gwiazda and Marciniak-Czochra (2016), Eq. (13); domination by `|w|` derived here. -/
theorem integrable_tilt (hw : Integrable w μ) (hg : Measurable g)
    (hn : ∀ᵐ x ∂μ, 0 ≤ g x) (t : ℝ) :
    Integrable (fun x => w x * Real.exp (-g x * max t 0)) μ := by
  refine hw.abs.mono' (hw.aestronglyMeasurable.mul
    ((hg.neg.mul_const (max t 0)).exp.aestronglyMeasurable)) ?_
  filter_upwards [hn] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) (le_max_right _ _)))

/-- For a measurable real gap `g`, nonnegative almost everywhere under `μ`, and an
integrable real weight `w`, the time-`t` damped `L¹` density is `w exp(-g max(t,0))`.
The truncation keeps the density integrable also at negative times.
Sources: Busse, Gwiazda and Marciniak-Czochra (2016), Eq. (13); abstract relative weight. -/
noncomputable def tilt (hw : Integrable w μ) (hg : Measurable g) (hn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (t : ℝ) : α →₁[μ] ℝ := (integrable_tilt hw hg hn t).toL1 _

/-- For integrable real `w` and measurable real `g`, the plateau density in `L¹(μ)`
is `w` on the zero set of `g` and zero elsewhere.
Sources: Busse, Gwiazda and Marciniak-Czochra (2016), Theorem 1(ii); relative-weight limit. -/
noncomputable def plateau (hw : Integrable w μ) (hg : Measurable g) : α →₁[μ] ℝ :=
  (hw.indicator (measurableSet_eq_fun hg measurable_const : MeasurableSet {x | g x = 0})).toL1 _

private theorem coe_plateau (hw : Integrable w μ) (hg : Measurable g) :
    ⇑(plateau hw hg) =ᵐ[μ] {x | g x = 0}.indicator w := Integrable.coeFn_toL1 _

/-- A measurable real gap nonnegative almost everywhere and an integrable real weight yield
strong `L¹(μ)` convergence of the exponential tilts to the initial weight on the zero-gap
plateau, with no separation assumption on the remaining gaps.
Sources: Busse, Gwiazda and Marciniak-Czochra (2016), Eq. (13) for the exponential
representation. The strong relative-weight limit is derived here by dominated convergence. -/
theorem tendsto_tilt (hw : Integrable w μ) (hg : Measurable g) (hn : ∀ᵐ x ∂μ, 0 ≤ g x) :
    Tendsto (tilt hw hg hn) atTop (𝓝 (plateau hw hg)) := by
  let s := {x | g x = 0}
  let f (t x) := w x * Real.exp (-g x * max t 0)
  have hs : MeasurableSet s := measurableSet_eq_fun hg measurable_const
  have hlim : Tendsto (fun t => ∫ x, dist (f t x) (s.indicator w x) ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero α ℝ (μ := μ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun x => |w x|)
    · exact .of_forall fun t => (integrable_tilt hw hg hn t).aestronglyMeasurable.dist
        (hw.indicator hs).aestronglyMeasurable
    · apply Eventually.of_forall
      intro t
      filter_upwards [hn] with x hx
      by_cases h : g x = 0
      · simp [s, f, h]
      · simp only [s, f, indicator_of_notMem (show x ∉ {x | g x = 0} from h), dist_zero_right,
          Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (abs_nonneg _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) (le_max_right _ _)))
    · exact hw.abs
    · filter_upwards [hn] with x hx
      by_cases h : g x = 0
      · simp [s, f, h]
      · have ht : Tendsto (fun t : ℝ => max t 0) atTop atTop :=
          tendsto_atTop_mono (fun _ => le_max_left _ _) tendsto_id
        have he := Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg
          (neg_neg_of_pos (lt_of_le_of_ne hx (Ne.symm h))))
        have h0 : Tendsto (fun t => f t x) atTop (𝓝 0) := by
          simpa only [f, Function.comp_def, mul_zero] using (tendsto_const_nhds (x := w x)).mul he
        simpa [s, h] using h0.dist (tendsto_const_nhds (x := (0 : ℝ)))
  rw [tendsto_iff_dist_tendsto_zero]
  apply hlim.congr
  intro t
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [(integrable_tilt hw hg hn t).coeFn_toL1, coe_plateau hw hg] with x hx hy
  rw [hy]
  exact congrArg (fun z => dist z (s.indicator w x)) hx.symm

/-- Suppose `g` is measurable and nonnegative almost everywhere and `w` is an integrable,
possibly signed weight whose zero-gap plateau has nonzero total mass. The tilt mass tends to
that nonzero mass, so it is nonzero for all sufficiently large times, though it may vanish
earlier. From then on, dividing each tilt by its mass gives a normalized density that converges
strongly in `L¹(μ)` to the plateau density divided by its mass.
Sources: Busse, Gwiazda and Marciniak-Czochra (2016), Theorem 1(ii); normalized
relative-weight statement derived here. -/
theorem tendsto_normalized_tilt (hw : Integrable w μ) (hg : Measurable g)
    (hn : ∀ᵐ x ∂μ, 0 ≤ g x) (hm : L1.integral (plateau hw hg) ≠ 0) :
    Tendsto (fun t => (L1.integral (tilt hw hg hn t))⁻¹ • tilt hw hg hn t) atTop
      (𝓝 ((L1.integral (plateau hw hg))⁻¹ • plateau hw hg)) := by
  have ht := tendsto_tilt hw hg hn
  exact (((L1.continuous_integral.tendsto _).comp ht).inv₀ hm).smul ht

/-- The integrated plateau weight is strictly positive when `g` is measurable, `w` is
integrable and strictly positive almost everywhere, and the zero set of `g` has positive
`μ`-measure. Its mass is at most the mass of every tilt for an a.e. nonnegative gap.
Sources: Busse, Gwiazda and Marciniak-Czochra (2016), Theorem 1(ii); the positive measure
condition here uses the same measure as the integral. -/
theorem plateau_mass_bounds (hw : Integrable w μ) (hg : Measurable g)
    (hn : ∀ᵐ x ∂μ, 0 ≤ g x) (hp : ∀ᵐ x ∂μ, 0 < w x) (hm : 0 < μ {x | g x = 0}) :
    0 < L1.integral (plateau hw hg) ∧
    ∀ t, L1.integral (plateau hw hg) ≤ L1.integral (tilt hw hg hn t) := by
  let s := {x | g x = 0}
  have hs : MeasurableSet s := measurableSet_eq_fun hg measurable_const
  have hme : L1.integral (plateau hw hg) = ∫ x, s.indicator w x ∂μ :=
    (L1.integral_eq_integral _).trans (integral_congr_ae (coe_plateau hw hg))
  rw [hme]
  constructor
  · apply (integral_pos_iff_support_of_nonneg_ae _ (hw.indicator hs)).2
    · have heq : Function.support (s.indicator w) =ᵐ[μ] s := by
        filter_upwards [hp] with x hx
        by_cases h : x ∈ s <;> simp [Function.mem_support, h, hx.ne']
      rwa [measure_congr heq]
    · filter_upwards [hp] with x hx
      by_cases h : x ∈ s <;> simp [h, hx.le]
  · intro t
    rw [L1.integral_eq_integral, integral_congr_ae (show ⇑(tilt hw hg hn t) =ᵐ[μ] _ from
      (integrable_tilt hw hg hn t).coeFn_toL1)]
    apply integral_mono_ae (hw.indicator hs) (integrable_tilt hw hg hn t)
    filter_upwards [hp] with x hx
    by_cases h : x ∈ s
    · have hz : g x = 0 := h
      simp [h, hz]
    · rw [indicator_of_notMem h]
      exact mul_nonneg hx.le (Real.exp_pos _).le

/-- Suppose `w` is integrable and nonnegative almost everywhere and `g` is measurable with
values in `[0,1]` almost everywhere. The untruncated mass `Z(r) = ∫ w exp(-g r) dμ` has a
two-sided derivative at every `s ≥ 0`, including `s = 0`. Its derivative is
`Z'(s) = -∫ g w exp(-g s) dμ`, with `-Z(s) ≤ Z'(s) ≤ 0`. In contrast, `tilt` uses
`max r 0` in its exponent: at zero the same formula for its mass gives the right derivative,
not in general a two-sided derivative.
Sources: Busse, Gwiazda and Marciniak-Czochra (2016), Eqs. (13), (25);
bounded-gap Laplace differentiation derived here. -/
theorem hasDerivAt_tilt_mass (hw : Integrable w μ) (hg : Measurable g)
    (hwp : ∀ᵐ x ∂μ, 0 ≤ w x) (hgap : ∀ᵐ x ∂μ, g x ∈ Icc 0 1) {s : ℝ} (hs : 0 ≤ s) :
    let Z := fun r : ℝ => ∫ x, w x * Real.exp (-g x * r) ∂μ
    let Z' := ∫ x, w x * Real.exp (-g x * s) * -g x ∂μ
    HasDerivAt Z Z' s ∧ -Z s ≤ Z' ∧ Z' ≤ 0 := by
  let F (r : ℝ) (x : α) := w x * Real.exp (-g x * r)
  let F' (r : ℝ) (x : α) := F r x * -g x
  have hFm (r : ℝ) : AEStronglyMeasurable (F r) μ :=
    hw.aestronglyMeasurable.mul ((hg.neg.mul_const r).exp.aestronglyMeasurable)
  have hi : Integrable (F s) μ := by
    simpa only [F, max_eq_left hs] using integrable_tilt hw hg (hgap.mono fun _ h => h.1) s
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (Ioi_mem_nhds (by linarith : -1 < s)) (Eventually.of_forall hFm) hi
    ((hFm s).mul hg.neg.aestronglyMeasurable) (bound := fun x => |w x| * Real.exp 1) (by
      filter_upwards [hgap] with x hx
      intro r hr
      have hr' : -1 < r := hr
      have he : Real.exp (-g x * r) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by
        nlinarith only [mul_nonneg hx.1 (show 0 ≤ r + 1 by linarith), hx.2])
      simp only [F', F, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg hx.1]
      exact (mul_le_of_le_one_right (by positivity) hx.2).trans
        (mul_le_mul_of_nonneg_left he (abs_nonneg _))) (hw.abs.mul_const _) (by
      apply Eventually.of_forall
      intro x r _
      have hh := (((hasDerivAt_id r).const_mul (-g x)).exp).const_mul (w x)
      simpa [F, F', mul_assoc] using hh)
  refine ⟨hdiff.2, ?_, ?_⟩
  · rw [← integral_neg]
    apply integral_mono_ae hi.neg hdiff.1
    filter_upwards [hwp, hgap] with x hx h
    dsimp [F', F]
    have bound := mul_nonneg (mul_nonneg hx (Real.exp_pos (-g x * s)).le) (sub_nonneg.mpr h.2)
    linarith only [bound]
  · apply integral_nonpos_of_ae
    filter_upwards [hwp, hgap] with x hx h
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx (Real.exp_pos _).le) (neg_nonpos.mpr h.1)

/-- For an integrable weight `w` and a measurable gap in `[0,1]` almost everywhere, the
negative gap times the weight is integrable. This is the initial derivative weight.
Sources: Busse, Gwiazda and Marciniak-Czochra (2016), Eq. (13); bounded multiplication. -/
theorem integrable_gap_weight (hw : Integrable w μ) (hg : Measurable g)
    (hgap : ∀ᵐ x ∂μ, g x ∈ Icc 0 1) : Integrable (fun x => -g x * w x) μ := by
  apply hw.abs.mono' (hg.neg.aestronglyMeasurable.mul hw.aestronglyMeasurable)
  filter_upwards [hgap] with x hx
  change ‖-g x * w x‖ ≤ |w x|
  simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hx.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hx.2

/-- At each nonnegative real time, with a right derivative at zero, the derivative in
`L¹(μ)` of a tilted integrable real weight is the tilt of its negative gap-weight. The gap
is measurable and lies in `[0,1]` almost everywhere.
Sources: Busse, Gwiazda and Marciniak-Czochra (2016), Eq. (13); the norm derivative is
derived here by applying dominated convergence to the difference quotients. -/
theorem hasDerivWithinAt_tilt (hw : Integrable w μ) (hg : Measurable g)
    (hgap : ∀ᵐ x ∂μ, g x ∈ Icc 0 1) {s : ℝ} (hs : 0 ≤ s) :
    let hn := hgap.mono fun _ hx => hx.1
    HasDerivWithinAt (tilt hw hg hn) (tilt (integrable_gap_weight hw hg hgap) hg hn s)
      (Ici 0) s := by
  let hn := hgap.mono fun _ hx => hx.1
  let F := tilt hw hg hn
  let G := tilt (integrable_gap_weight hw hg hgap) hg hn s
  let f (x : α) (r : ℝ) := w x * Real.exp (-g x * r)
  let h x := -g x * f x s
  have hF (r : ℝ) (hr : 0 ≤ r) : ⇑(F r) =ᵐ[μ] fun x => f x r := by
    simpa only [F, tilt, f, max_eq_left hr] using (integrable_tilt hw hg hn r).coeFn_toL1
  have hG : ⇑G =ᵐ[μ] h := by
    simpa only [G, tilt, h, f, max_eq_left hs, mul_assoc] using
      (integrable_tilt (integrable_gap_weight hw hg hgap) hg hn s).coeFn_toL1
  have hfd (x : α) (r : ℝ) : HasDerivAt (f x) (-g x * f x r) r := by
    have hh := (((hasDerivAt_id r).const_mul (-g x)).exp).const_mul (w x)
    change HasDerivAt (fun y => w x * Real.exp (-g x * y))
      (-g x * (w x * Real.exp (-g x * r))) r
    simpa only [id_eq, mul_one, mul_assoc, mul_comm, mul_left_comm] using hh
  let l := 𝓝[Ici 0 \ {s}] s
  let H (r : ℝ) (x : α) := dist (slope (f x) s r) (h x)
  have hlim : Tendsto (fun r => ∫ x, H r x ∂μ) l (𝓝 0) := by
    rw [← integral_zero α ℝ (μ := μ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun x => 2 * |w x|)
    · apply Eventually.of_forall
      intro r
      have hm (q : ℝ) : AEStronglyMeasurable (fun x => f x q) μ :=
        hw.aestronglyMeasurable.mul ((hg.neg.mul_const q).exp.aestronglyMeasurable)
      simp only [H, slope_def_field, div_eq_mul_inv, h]
      exact (((hm r).sub (hm s)).mul_const _).dist
        (hg.neg.aestronglyMeasurable.mul (hm s))
    · filter_upwards [self_mem_nhdsWithin (s := Ici 0 \ {s})] with r hr
      filter_upwards [hgap] with x hx
      have hbd (q : ℝ) (hq : 0 ≤ q) : ‖-g x * f x q‖ ≤ |w x| := by
        have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.1) hq)
        simp only [f, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hx.1,
          abs_of_pos (Real.exp_pos _)]
        exact (mul_le_of_le_one_left (by positivity) hx.2).trans
          (mul_le_of_le_one_right (abs_nonneg _) he)
      have hlip : LipschitzOnWith (Real.nnabs (w x)) (f x) (Ici 0) :=
        (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
          (fun q _ => (hfd x q).hasDerivWithinAt) (fun q hq => by exact_mod_cast hbd q hq)
      have hd := hlip.dist_le_mul r hr.1 s hs
      simp only [Real.dist_eq, Real.coe_nnabs] at hd
      have hsl : ‖slope (f x) s r‖ ≤ |w x| := by
        rw [slope_def_field, Real.norm_eq_abs, abs_div]
        exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hr.2))).mpr hd
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      exact (dist_le_norm_add_norm _ _).trans (by linarith only [hsl, hbd s hs])
    · exact hw.abs.const_mul _
    · apply Eventually.of_forall
      intro x
      have hh := (hasDerivWithinAt_iff_tendsto_slope.mp ((hfd x s).hasDerivWithinAt (s := Ici 0)))
      simpa only [H, h, dist_self] using hh.dist (tendsto_const_nhds (x := -g x * f x s))
  change HasDerivWithinAt F G (Ici 0) s
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_dist_tendsto_zero]
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ici 0 \ {s})] with r hr
  rw [L1.dist_eq_integral_dist, slope_def_module]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul ((r - s)⁻¹) (F r - F s), Lp.coeFn_sub (F r) (F s),
    hF r hr.1, hF s hs, hG] with x hsm hsub hrx hsx hgx
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hsm hsub
  simp only [H, slope_def_field, hsm, hsub, hrx, hsx, hgx, div_eq_inv_mul]

end MeasureTheory.ExponentialPlateau
