/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

/-- **The unique symmetric three-level squared-error quantizer of a standard normal.**
Report zero for $|x|\le t$ and $\pm a$ outside, with the sign of $x$, $t\ge0$, and
real amplitude $a$. Relative to always reporting zero, the mean reduction in squared
error is twice the upper-tail integral of $2ax-a^2$. There is a unique optimal
threshold, it lies strictly between zero and one, and its amplitude is twice the
threshold. It is the unique positive solution of $2t(1-\Phi(t))=\varphi(t)$, where
$\Phi$ and $\varphi$ are the standard normal distribution and density.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, fixes the standard Gaussian density and
distribution function. The optimal symmetric three-level approximation and its unique threshold
are proved here. -/
theorem three_level_gaussian_quantizer :
    let φ := gaussianPDFReal 0 1
    let Q := fun t => 1-cdf (gaussianReal 0 1) t
    let gain := fun t a : ℝ => 2*∫ x in Ioi t, (2*a*x-a^2)*φ x
    ∃ t∈Ioo (0:ℝ) 1, (∀ u,0<u → (2*u*Q u=φ u ↔ u=t)) ∧
      ∀ u a,0≤u → gain u a≤gain t (2*t) ∧ (gain u a=gain t (2*t) ↔ u=t ∧ a=2*t) := by
  intro φ Q gain
  have pφ t : 0<φ t := gaussianPDFReal_pos _ _ _ one_ne_zero
  have pQ t : 0<Q t := by
    dsimp only [Q]; exact sub_pos.mpr ((strictMono_cdf_gaussianReal 0 one_ne_zero
      (lt_add_one t)).trans_le (cdf_le_one _ _))
  have dq t : HasDerivAt Q (-φ t) t := by simpa [Q,φ] using (hasDerivAt_stdNormal_cdf t).const_sub 1
  have dp t : HasDerivAt φ (-t*φ t) t := by
    have form : φ=fun x : ℝ => (sqrt (2*π))⁻¹*exp (-x^2/2) := by
      funext x; simp [φ,gaussianPDFReal_def]
    have d : HasDerivAt (fun x : ℝ => -x^2/2) (-t) t := by
      convert (hasDerivAt_pow 2 t).neg.div_const 2 using 1; ring
    rw [form]; convert d.exp.const_mul _ using 1; ring
  have tailQ : Tendsto Q atTop (𝓝 0) := by
    simpa only [Q,sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_cdf_atTop (gaussianReal 0 1))
  have tailφ : Tendsto φ atTop (𝓝 0) := by
    have d : Tendsto (fun t : ℝ => t^2/2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2≠0)).atTop_div_const (by norm_num)
    have e := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp d)
    simpa [φ,gaussianPDFReal_def,Function.comp_def,neg_div] using e.const_mul (sqrt (2*π))⁻¹
  let L := fun u : ℝ => Q u-u/(1+u^2)*φ u
  have dl t : HasDerivAt L (-2*φ t/(1+t^2)^2) t := by
    have dn : HasDerivAt (fun u : ℝ => 1+u^2) (2*t) t := by
      convert (hasDerivAt_pow 2 t).const_add 1 using 1; ring
    convert (dq t).sub (((hasDerivAt_id t).div dn (by positivity)).mul (dp t)) using 1 <;>
      first | rfl | (simp only [Pi.div_apply,id_eq]; field_simp; ring)
  have dec : StrictAnti L := strictAnti_of_deriv_neg fun x => (dl x).deriv ▸ by
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (pφ x)) (by positivity)
  have tend : Tendsto L atTop (𝓝 0) := by
    have term : Tendsto (fun x : ℝ => x/(1+x^2)*φ x) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tailφ
      · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx; exact mul_nonneg (div_nonneg hx
          (by positivity)) (pφ _).le
      · filter_upwards with x; apply mul_le_of_le_one_left (pφ _).le
        apply (div_le_one (by positivity)).mpr; nlinarith only [sq_nonneg (x-1)]
    simpa [L] using tailQ.sub term
  have mills t : 0<L t := by
    have nn : 0≤L (t+1) := le_of_tendsto tend (by
      filter_upwards [eventually_ge_atTop (t+1)] with x hx using dec.antitone hx)
    exact nn.trans_lt (dec (lt_add_one _))
  let R := fun t => t*Q t/φ t
  have dr t : HasDerivAt R (((1+t^2)*Q t-t*φ t)/φ t) t := by
    convert ((hasDerivAt_id t).mul (dq t)).div (dp t) (pφ t).ne' using 1 <;>
      first | rfl | (simp only [Pi.mul_apply,id_eq]; field_simp; ring)
  have inc : StrictMono R := strictMono_of_deriv_pos fun t => (dr t).deriv ▸ div_pos (by
    have e := mul_pos (mills t) (by positivity : 0<1+t^2)
    dsimp only [L] at e; field_simp at e; linarith only [e]) (pφ _)
  have zero : R 0=0 := by simp [R]
  have high : 1/2<R 1 := by
    apply (lt_div_iff₀ (pφ 1)).mpr; have h := mills 1; norm_num [L] at h ⊢; linarith
  obtain ⟨t,ht,root⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num)
    (fun x _ => (dr x).continuousAt.continuousWithinAt)
    (show 1/2∈Icc (R 0) (R 1) by rw [zero]; exact ⟨by norm_num,high.le⟩)
  have pos : 0<t := ht.1.lt_of_ne (by rintro rfl; linarith only [root,zero])
  have small : t<1 := ht.2.lt_of_ne (by rintro rfl; linarith only [root,high])
  have crit : t*Q t=1/2*φ t := (div_eq_iff (pφ t).ne').mp root
  let V := fun u => 2*(φ u)^2/Q u
  have dv u : HasDerivAt V (2*φ u^2*(φ u-2*u*Q u)/(Q u)^2) u := by
    convert (((dp u).pow 2).const_mul 2).div (dq u) (pQ u).ne' using 1
    simp only [Pi.pow_apply]; ring
  have vl : StrictMonoOn V (Iic t) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic _)
      (fun u _ => (dv u).continuousAt.continuousWithinAt)
    intro u hu; rw [interior_Iic] at hu; have h := (inc hu).trans_eq root; rw [dv u |>.deriv]
    have cmp := (div_lt_iff₀ (pφ u)).mp h
    exact div_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos (pφ u))) (by linarith))
      (sq_pos_of_pos (pQ u))
  have vr : StrictAntiOn V (Ici t) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun u _ => (dv u).continuousAt.continuousWithinAt)
    intro u hu; rw [interior_Ici] at hu; have h := root ▸ inc (show t<u from hu); rw [(dv u).deriv]
    have cmp := (lt_div_iff₀ (pφ u)).mp (show 1/2<R u from h)
    have num := mul_neg_of_pos_of_neg (mul_pos two_pos (sq_pos_of_pos (pφ u)))
      (show φ u-2*u*Q u<0 by linarith)
    exact div_neg_of_neg_of_pos num (sq_pos_of_pos (pQ u))
  have gap u a (hu : 0≤u) : V u-gain u a=2*Q u*(a-φ u/Q u)^2 := by
    have dz x : HasDerivAt (fun t => -φ t) (x*φ x) x := by
      simpa only [Pi.neg_def,neg_mul,neg_neg] using (dp x).neg
    have lim : Tendsto (fun t => -φ t) atTop (𝓝 0) := by simpa using tailφ.neg
    have der := fun x (_ : x∈Ici u) => dz x
    have non := fun x (hx : x∈Ioi u) => mul_nonneg (hu.trans hx.le) (pφ x).le
    have m₁ := integral_Ioi_of_hasDerivAt_of_nonneg' der non lim
    have i₁ := integrableOn_Ioi_deriv_of_nonneg' der non lim
    have m₀ := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x (_ : x∈Ici u) => hasDerivAt_stdNormal_cdf x)
      (integrable_gaussianPDFReal _ _).integrableOn (tendsto_cdf_atTop (gaussianReal 0 1))
    have eq x : (2*a*x-a^2)*φ x=(2*a)*(x*φ x)-a^2*φ x := by ring
    dsimp only [gain,V]; simp_rw [eq]
    rw [integral_sub (i₁.const_mul _) ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul _),
      integral_const_mul,integral_const_mul,m₁,show (∫ x in Ioi u,φ x)=Q u from m₀]
    field_simp [(pQ u).ne']; ring
  have amp : 2*t=φ t/Q t := (eq_div_iff (pQ t).ne').mpr (by linarith only [crit])
  have opt : V t=gain t (2*t) := sub_eq_zero.mp (by rw [gap t _ pos.le,amp,sub_self]; ring)
  refine ⟨t,⟨pos,small⟩,?_,?_⟩
  · intro u _; constructor
    · intro eq; apply inc.injective; rw [root]; apply (div_eq_iff (pφ u).ne').mpr; linarith
    · rintro rfl; linarith
  intro u a hu
  have first : gain u a≤V u := sub_nonneg.mp ((gap u a hu).symm ▸
    mul_nonneg (mul_pos two_pos (pQ u)).le (sq_nonneg _))
  have best : V u≤V t ∧ (V u=V t → u=t) := by
    rcases le_total u t with h|h
    · exact ⟨vl.monotoneOn h le_rfl h,vl.injOn h le_rfl⟩
    · exact ⟨vr.antitoneOn le_rfl h h,vr.injOn h le_rfl⟩
  refine ⟨(first.trans best.1).trans_eq opt,⟨?_,fun ⟨h,e⟩ => by rw [h,e]⟩⟩
  intro eq; have atT := best.2 (le_antisymm best.1 (opt.trans eq.symm ▸ first)); subst u
  have z := gap t a hu; rw [opt,eq,sub_self] at z
  have square := (mul_eq_zero.mp z.symm).resolve_left (mul_pos two_pos (pQ t)).ne'
  have e := sub_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp square)
  exact ⟨rfl,(eq_div_iff (pQ t).ne').mp e |> fun h => mul_right_cancel₀ (pQ t).ne' (by linarith)⟩

end MathlibExt.Probability
