/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology

private noncomputable abbrev φ := gaussianPDFReal 0 1
private noncomputable def mass (t : ℝ) := ∫ x in Ioi t,φ x
private lemma φpos x : 0<φ x := gaussianPDFReal_pos _ _ _ one_ne_zero
private lemma mass_pos (t : ℝ) : 0<mass t := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun x => (φpos x).le)
    (integrable_gaussianPDFReal 0 1).integrableOn).mpr
  have eq : Function.support φ=univ := eq_univ_of_forall fun x => (φpos x).ne'
  simp [eq]
private lemma mills : Tendsto (fun t => mass t/(φ t/t)) atTop (𝓝 1) := by
  have I := integrable_gaussianPDFReal 0 1
  have cont : Continuous φ := by
    rw [show φ=gaussianPDFReal 0 1 from rfl,gaussianPDFReal_def]; fun_prop
  have tail t : HasDerivAt mass (-φ t) t := by
    have eq : mass = fun x => mass 0 - ∫ u in (0:ℝ)..x,φ u := by
      funext x
      have H := intervalIntegral.integral_interval_add_Ioi (b := x) (a := 0)
        I.integrableOn I.integrableOn
      dsimp only [mass]; linarith only [H]
    rw [eq]; simpa using (intervalIntegral.integral_hasDerivAt_right (I.intervalIntegrable ..)
      cont.stronglyMeasurable.stronglyMeasurableAtFilter cont.continuousAt).const_sub (mass 0)
  have dif t : HasDerivAt φ (-t*φ t) t := by
    have base : HasDerivAt (fun x : ℝ => -(x^2)/2) (-t) t := by
      convert (hasDerivAt_pow 2 t).neg.div_const 2 using 1; ring
    have eq : φ=fun t : ℝ => (sqrt (2*π))⁻¹*exp (-(t^2)/2) := by
      funext x; simp [gaussianPDFReal_def]
    rw [eq]; convert base.exp.const_mul _ using 1; ring
  have small : Tendsto φ atTop (𝓝 0) := by
    have E : Tendsto (fun x : ℝ => -(x^2)/2) atTop atBot := by
      have D : Tendsto (fun x : ℝ => x^2/2) atTop atTop :=
        (tendsto_pow_atTop (by decide : 2≠0)).atTop_div_const (by norm_num)
      simpa only [Function.comp_def,neg_div] using tendsto_neg_atTop_atBot.comp D
    simpa [gaussianPDFReal_def] using (tendsto_exp_atBot.comp E).const_mul (sqrt (2*π))⁻¹
  have nz := eventually_gt_atTop (0:ℝ)
  apply HasDerivAt.lhopital_zero_atTop (f' := fun t => -φ t)
    (g' := fun t => ((-t*φ t)*t-φ t)/t^2) (.of_forall tail)
  · filter_upwards [nz] with t pos; convert (dif t).div (hasDerivAt_id t) pos.ne' using 1
    · funext x; rfl
    · simp only [id_eq,mul_one]
  · filter_upwards [nz] with t pos
    apply div_ne_zero _ (pow_ne_zero _ pos.ne')
    nlinarith [φpos t,mul_nonneg (sq_nonneg t) (φpos t).le]
  · exact tendsto_integral_Ioi_zero tendsto_id
  · exact small.div_atTop tendsto_id
  · have T := tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop (by decide : 2≠0) : Tendsto (fun x : ℝ => x^2) atTop atTop)
    have H : Tendsto (fun x : ℝ => (1+(x^2)⁻¹)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.add T).inv₀ (by norm_num : (1+(0:ℝ))≠0)
    apply H.congr'; filter_upwards [nz] with t pos
    have den : -t*φ t*t-φ t≠0 := by nlinarith only [φpos t,mul_nonneg (sq_nonneg t) (φpos t).le]
    have den' : 1+(t^2)⁻¹≠0 := by positivity
    rw [inv_eq_one_div,div_div_eq_mul_div]
    apply (div_eq_div_iff den' den).mpr
    field_simp [pos.ne']; ring

/-- **Gaussian profile at the volume of a rare threshold.**
Let $\alpha$ approach zero through positive values. At each sufficiently small such volume
choose its standard normal upper-tail threshold $t$, so $\Pr[Z>t]=\alpha$ for a standard
normal $Z$. Then the Gaussian density at $t$, divided by $\alpha\sqrt{2\ln(1/\alpha)}$,
tends to one. This is the small-volume asymptotic of the Gaussian isoperimetric profile.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 5.27, p. 125, for the profile composed with the inverse tail
function. The equivalent ratio limit for any eventually valid choice of thresholds is proved
here. -/
theorem rare_gaussian_threshold_profile (t : ℝ → ℝ)
    (quant : ∀ᶠ a in 𝓝[>] (0 : ℝ), (∫ x in Ioi (t a), gaussianPDFReal 0 1 x) = a) :
    Tendsto (fun a => gaussianPDFReal 0 1 (t a)/(a*sqrt (2*log (1/a)))) (𝓝[>] 0) (𝓝 1) := by
  change ∀ᶠ a in _, mass (t a)=a at quant
  have top : Tendsto t (𝓝[>] 0) atTop := by
    apply tendsto_atTop.2; intro b
    filter_upwards [quant,show ∀ᶠ a : ℝ in 𝓝[>] 0,a<mass b from
      nhdsWithin_le_nhds (gt_mem_nhds (mass_pos b))] with a ha h
    by_contra! ne
    have H : mass b ≤ mass (t a) := setIntegral_mono_set
      (integrable_gaussianPDFReal 0 1).integrableOn
      (Filter.Eventually.of_forall fun x => (φpos x).le)
      (Filter.Eventually.of_forall (Ioi_subset_Ioi ne.le))
    linarith
  let u x := mass x/(φ x/x)
  have lu : Tendsto (fun x => log (u x)) atTop (𝓝 0) := by simpa using mills.log (by norm_num)
  have invsq := tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop (by decide : 2≠0) : Tendsto (fun x : ℝ => x^2) atTop atTop)
  have logx : Tendsto (fun x : ℝ => log x/x^2) atTop (𝓝 0) := by
    simpa only [rpow_two] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<2)).tendsto_div_nhds_zero
  let C := (sqrt (2*π))⁻¹; have Cp : 0<C := by dsimp [C]; positivity
  have rate : Tendsto (fun x => 2*log (1/mass x)/x^2) atTop (𝓝 1) := by
    have H : Tendsto (fun x : ℝ => 1+2*(log x/x^2-log C*(x^2)⁻¹-log (u x)*(x^2)⁻¹))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        (((logx.sub (invsq.const_mul (log C))).sub (lu.mul invsq)).const_mul 2)
    apply H.congr'; filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
    have eq : φ x=C*exp (-(x^2)/2) := by simp [C,gaussianPDFReal_def]
    have E : log (u x) = log (mass x) - (log C - x^2/2 - log x) := by
      dsimp only [u]
      rw [log_div (mass_pos x).ne' (div_pos (φpos x) xp).ne',log_div (φpos x).ne' xp.ne',eq,
        log_mul Cp.ne' (exp_pos _).ne',log_exp]; ring
    rw [E,one_div,log_inv (mass x)]; field_simp; ring
  have root : Tendsto (fun x => sqrt (2*log (1/mass x))/x) atTop (𝓝 1) := by
    have H := rate.sqrt; rw [sqrt_one] at H; apply H.congr';
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
    rw [sqrt_div' _ (sq_nonneg x),sqrt_sq xp.le]
  have limit := (mills.mul root).inv₀ (by norm_num : (1:ℝ)*1≠0)
  have out := limit.comp top; simp only [one_mul,inv_one] at out
  apply out.congr'; filter_upwards [quant,top.eventually (eventually_gt_atTop (0:ℝ))] with a h pos
  dsimp only [Function.comp_def,Pi.mul_apply]; rw [h]; field_simp

end MathlibExt.Complexity
