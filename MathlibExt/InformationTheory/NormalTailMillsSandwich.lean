/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace InformationTheory

open ProbabilityTheory MeasureTheory Real Filter Set
open scoped Topology

/-- **The standard normal tail is asymptotic to its density divided by the threshold.**
For $t>0$, let $Q(t)$ be the probability above $t$ for the normal law of mean zero and
variance one, and let $f$ be its density. Then $t f(t)/(1+t^2)\le Q(t)\le f(t)/t$.
In particular, $tQ(t)/f(t)$ tends to one at positive infinity. Both inequalities use the
same threshold, not a shifted tail or a probability of a two-sided event.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part V, Exercise V.25, (V.8), p. 551, asks for these two density-relative
bounds and an additional exponential upper bound. The normalized tail limit is derived here;
no new exponential bound is asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem normal_tail_mills_sandwich :
    let f := gaussianPDFReal 0 1
    let Q := fun t => (gaussianReal 0 1).real (Ioi t)
    (∀ t : ℝ, 0 < t → t*f t/(1+t^2) ≤ Q t ∧ Q t ≤ f t/t) ∧
      Tendsto (fun t => t*Q t/f t) atTop (𝓝 1) := by
  intro f Q
  have fpos x : 0 < f x := gaussianPDFReal_pos _ _ _ one_ne_zero
  let c := (√(2*π))⁻¹
  have form x : f x=c*exp (-x^2/2) := by simp [f,c,gaussianPDFReal]
  have der x : HasDerivAt f (-x*f x) x := by
    have d := (((hasDerivAt_id x).pow 2).neg.div_const 2).exp.const_mul c
    convert d using 1
    · funext z;exact form z
    · rw [form];dsimp;ring
  have limf : Tendsto f atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => -x^2/2) atTop atBot := by
      have h := (tendsto_pow_atTop (by decide : 2≠0) :
        Tendsto (fun x:ℝ => x^2) atTop atTop).atTop_div_const (by norm_num : (0:ℝ)<2)
      simpa only [neg_div] using tendsto_neg_atBot_iff.mpr h
    rw [show f=(fun x => c*exp (-x^2/2)) from funext form]
    simpa using (tendsto_const_nhds (x := c)).mul (tendsto_exp_atBot.comp h)
  let g := fun x => f x/x
  let v := fun x => f x*(1+1/x^2)
  have lim : Tendsto g atTop (𝓝 0) := by
    simpa [g,div_eq_mul_inv] using limf.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have prob t : Q t=∫ x in Ioi t,f x := by
    rw [show Q t = (gaussianReal 0 1 (Ioi t)).toReal by rfl,
      gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun x => (fpos x).le)]
  have bounds t (tp : 0<t) : t*f t/(1+t^2)≤Q t ∧ Q t≤f t/t := by
    have dg x (hx : x ∈ Ici t) : HasDerivAt g (-v x) x := by
      have xp := tp.trans_le hx
      have h := (der x).div (hasDerivAt_id x) xp.ne'
      change HasDerivAt g _ x at h
      convert h using 1;dsimp [v];field_simp;ring
    have neg x (hx : x ∈ Ioi t) : -v x ≤ 0 := by
      apply neg_nonpos.mpr;exact mul_nonneg (fpos x).le (by positivity)
    have eq := integral_Ioi_of_hasDerivAt_of_nonpos' dg neg lim
    have int := integrableOn_Ioi_deriv_of_nonpos' dg neg lim
    have vi : IntegrableOn v (Ioi t) := by simpa using int.neg
    have vi_eq : (∫ x in Ioi t,v x)=f t/t := by rw [integral_neg] at eq;dsimp [g] at eq;linarith
    have fi : IntegrableOn f (Ioi t) := (integrable_gaussianPDFReal 0 1).restrict
    have le := setIntegral_mono_on fi vi measurableSet_Ioi fun x _ =>
      show f x ≤ v x by dsimp [v];nlinarith [mul_nonneg (fpos x).le (by positivity : 0≤1/x^2)]
    have ge := setIntegral_mono_on vi (fi.mul_const (1+1/t^2)) measurableSet_Ioi fun x hx =>
      show v x ≤ f x*(1+1/t^2) by
        apply mul_le_mul_of_nonneg_left _ (fpos x).le
        gcongr;exact le_of_lt hx
    rw [vi_eq,integral_mul_const,← prob] at ge
    refine ⟨?_,by rwa [prob,← vi_eq]⟩
    apply (div_le_iff₀ (by positivity : 0<1+t^2)).mpr
    field_simp [tp.ne'] at ge;nlinarith
  refine ⟨bounds,?_⟩
  have low : Tendsto (fun t:ℝ => (1+1/t^2)⁻¹) atTop (𝓝 1) := by
    have h : Tendsto (fun t:ℝ => 1/t^2) atTop (𝓝 0) := by
      simpa [one_div,Function.comp_def] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
        (tendsto_pow_atTop (by decide : 2≠0))
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add h |>.inv₀ (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have h := (bounds t ht).1;apply (le_div_iff₀ (fpos t)).mpr
    field_simp [ht.ne'] at h ⊢;nlinarith [mul_le_mul_of_nonneg_left h ht.le]
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    apply (div_le_one (fpos t)).mpr;nlinarith [(le_div_iff₀ ht).mp (bounds t ht).2]

end InformationTheory
