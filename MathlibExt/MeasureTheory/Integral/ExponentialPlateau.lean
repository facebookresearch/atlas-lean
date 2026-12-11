/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Exp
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
Sources: Busse, Gwiazda and Marciniak-Czochra (2016), Eqs. (13), (30); strong relative-weight
limit derived here by dominated convergence. -/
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
  change dist (f t x) (s.indicator w x) = _
  rw [hy]
  exact congrArg (fun z => dist z (s.indicator w x)) hx.symm

/-- If `g` is measurable and nonnegative almost everywhere, `w` is integrable, and the
integral of its zero-gap plateau density is nonzero, normalizing each exponential tilt by
its own total mass gives strong `L¹(μ)` convergence to the normalized plateau density.
Sources: Busse, Gwiazda and Marciniak-Czochra (2016), Theorem 1(ii); normalized
relative-weight statement derived here. -/
theorem tendsto_normalized_tilt (hw : Integrable w μ) (hg : Measurable g)
    (hn : ∀ᵐ x ∂μ, 0 ≤ g x) (hm : L1.integral (plateau hw hg) ≠ 0) :
    Tendsto (fun t => (L1.integral (tilt hw hg hn t))⁻¹ • tilt hw hg hn t) atTop
      (𝓝 ((L1.integral (plateau hw hg))⁻¹ • plateau hw hg)) := by
  have ht := tendsto_tilt hw hg hn
  exact (((L1.continuous_integral.tendsto _).comp ht).inv₀ hm).smul ht

end MeasureTheory.ExponentialPlateau
