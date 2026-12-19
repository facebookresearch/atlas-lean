/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.ClampedLaw
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

/-- **A bounded interval of Gaussian locations has an exact universal domination price.**
For unit-variance Gaussian densities with mean in $[a,b]$, the smallest multiplier $Z$
for which a single probability density times $Z$ dominates every member pointwise is
$1+(b-a)/\sqrt{2\pi}$. A minimizing density is flat on the interval and equals the
nearest endpoint's Gaussian density off it, all divided by $Z$. Every minimizing density
agrees with this one almost everywhere. A singleton interval has multiplier one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, gives the standard normal density. The universal
domination price for a bounded interval of Gaussian locations is proved here. -/
theorem gaussian_interval_envelope_price (a b : ℝ) (ab : a ≤ b) :
    let f := fun u x : ℝ => gaussianPDFReal u 1 x
    let E := fun x => f (max a (min b x)) x
    let Z := 1+(b-a)*f 0 0
    let density := fun (q : ℝ → ℝ) => Integrable q ∧ (∀ x,0≤q x) ∧ (∫ x,q x)=1
    let dom := fun (q : ℝ → ℝ) (c : ℝ) => ∀ u∈Icc a b,∀ x,f u x≤c*q x
    (∀ x,IsGreatest {v | ∃ u∈Icc a b,f u x=v} (E x)) ∧ (∫ x,E x)=Z ∧
      density (fun x => E x/Z) ∧ dom (fun x => E x/Z) Z ∧
      ∀ q,density q → ∀ c,dom q c → Z≤c ∧ (c=Z → q=ᵐ[volume] fun x => E x/Z) := by
  classical
  intro f E Z density dom
  have clamp x : max a (min b x)∈Icc a b := ⟨le_max_left ..,max_le ab (min_le_left ..)⟩
  have high x u (hu : u∈Icc a b) : f u x≤E x := by
    dsimp only [E,f,gaussianPDFReal]; apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr; simp only [NNReal.coe_one,mul_one]
    apply div_le_div_of_nonneg_right _ (by norm_num); apply neg_le_neg
    rcases le_total x a with l|l
    · rw [min_eq_right (l.trans ab),max_eq_left l]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu.1)
        (show 0≤u+a-2*x by linarith only [l,hu.1])]
    · rcases le_total x b with r|r
      · rw [min_eq_right r,max_eq_right l,sub_self,zero_pow (by decide : 2≠0)]; exact sq_nonneg _
      · rw [min_eq_left r,max_eq_right ab]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2)
          (show 0≤2*x-u-b by linarith only [r,hu.2])]
  have floor0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  have pZ : 0<Z := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr ab) floor0.le)
  have ht (u : ℝ) : (∫ x in Iic u,f u x)=1/2 := by
    have h := gaussianReal_Iic_mean_eq_half u (v := 1) one_ne_zero
    rw [gaussianReal_apply_eq_integral u one_ne_zero] at h
    have v := congrArg ENNReal.toReal h
    simpa [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
      (fun x _ => gaussianPDFReal_nonneg u 1 x)),f] using v
  have rt (u : ℝ) : (∫ x in Ioi u,f u x)=1/2 := by
    have v := intervalIntegral.integral_Iic_add_Ioi (b := u)
      (integrable_gaussianPDFReal u 1).integrableOn (integrable_gaussianPDFReal u 1).integrableOn
    change (∫ x in Iic u,f u x)+(∫ x in Ioi u,f u x)=_ at v
    rw [ht,integral_gaussianPDFReal_eq_one u one_ne_zero] at v; linarith
  let L := (Iic a).indicator (f a); let M := (Ioc a b).indicator (fun _ => f 0 0)
  let H := (Ioi b).indicator (f b)
  have split : E=fun x => L x+M x+H x := by
    funext x; dsimp only [E,L,M,H]; by_cases l : x≤a
    · simp [l,l.trans ab,not_lt.mpr l,not_lt.mpr (l.trans ab)]
    · have al := lt_of_not_ge l; by_cases r : x≤b
      · simp [l,r,al,not_lt.mpr r,max_eq_right al.le,f,gaussianPDFReal]
      · have br := lt_of_not_ge r; simp [l,r,br,min_eq_left br.le,max_eq_right ab]
  have iL : Integrable L := (integrable_gaussianPDFReal _ _).indicator measurableSet_Iic
  have iM : Integrable M :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  have iH : Integrable H := (integrable_gaussianPDFReal _ _).indicator measurableSet_Ioi
  have iE : Integrable E := split ▸ (iL.add iM).add iH
  have total : (∫ x,E x)=Z := by
    have iLM : Integrable (fun x => L x+M x) := iL.add iM
    rw [split,integral_add iLM iH,integral_add iL iM]; dsimp only [L,M,H]
    rw [integral_indicator measurableSet_Iic,integral_indicator measurableSet_Ioc,
      integral_indicator measurableSet_Ioi,ht,rt,setIntegral_const,Real.volume_real_Ioc_of_le ab]
    dsimp only [Z]; simp only [smul_eq_mul]; ring
  refine ⟨fun x => ⟨⟨_,clamp x,rfl⟩,fun _ ⟨u,hu,e⟩ => e ▸ high x u hu⟩,total,
    ⟨iE.div_const _,fun x => div_nonneg (gaussianPDFReal_nonneg ..) pZ.le,?_⟩,?_,?_⟩
  · rw [integral_div,total,div_self pZ.ne']
  · intro u hu x; rw [show Z*(E x/Z)=E x by field_simp]; exact high x u hu
  · rintro q ⟨iq,_,one⟩ c hc; have major x := hc _ (clamp x) x
    change ∀ x,E x≤c*q x at major
    have le := integral_mono iE (iq.const_mul c) major
    rw [total,integral_const_mul,one,mul_one] at le
    refine ⟨le,?_⟩; rintro rfl
    have zero : (∫ x,Z*q x-E x)=0 := by
      rw [integral_sub (iq.const_mul _) iE,integral_const_mul,total,one]; ring
    have ae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => sub_nonneg.mpr (major x))
      ((iq.const_mul Z).sub iE)).mp zero
    filter_upwards [ae] with x hx
    exact (eq_div_iff pZ.ne').mpr (by linarith only [show Z*q x-E x=0 from hx])

end MathlibExt.Probability
