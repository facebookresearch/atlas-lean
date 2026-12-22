/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open ProbabilityTheory MeasureTheory Real Set

private lemma tailInterval {h : ℝ} (hh : 1 ≤ h) :
    exp (-(3/2:ℝ)) * exp (-h^2/2) / (sqrt (2*π)*h) ≤ (gaussianReal 0 1).real (Ioi h) := by
  have hp : 0<h := by linarith
  let K := exp (-3/2:ℝ)*exp (-h^2/2)/sqrt (2*π)
  let I := Ioc h (h+1/h)
  have bound x (hx : x∈I) : K≤gaussianPDFReal 0 1 x := by
    have hs : 0<h⁻¹ := inv_pos.mpr hp; have hi : h⁻¹≤1 := inv_le_one_of_one_le₀ hh
    have xlo := hx.1; have xhi := hx.2
    have square := (sq_le_sq₀ (by linarith : 0≤x) (by positivity)).mpr xhi
    have cap : (h+1/h)^2≤h^2+3 := by
      have e : (h+1/h)^2=h^2+2+h⁻¹^2 := by field_simp; ring
      rw [e]; nlinarith [sq_le_sq₀ hs.le zero_le_one |>.mpr hi]
    dsimp only [K,gaussianPDFReal]; simp only [NNReal.coe_one,mul_one,sub_zero]
    rw [← exp_add,div_eq_inv_mul]; apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr; nlinarith only [square,cap]
  have mono := setIntegral_mono_on (μ := volume) (integrable_const (μ := volume.restrict I) K)
    (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc bound
  have val : (∫ x in I,gaussianPDFReal 0 1 x)=(gaussianReal 0 1).real I := by
    rw [measureReal_def,gaussianReal_apply_eq_integral 0 (by norm_num : (1:NNReal)≠0),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
        fun _ _ => gaussianPDFReal_nonneg ..)]
  rw [val,setIntegral_const,smul_eq_mul] at mono
  have len : volume.real I=1/h := by simp [I,Real.volume_real_Ioc,hp.le]
  rw [len] at mono
  apply le_trans _ (mono.trans (measureReal_mono (show I ⊆ Ioi h from fun _ hx => hx.1)))
  dsimp only [K]; exact le_of_eq (by ring)

/-- **Gaussian smoothing cannot improve the worst-case tail order beyond a square-root log.**
Fix $0<r<1$. For every $t\ge e^{1/2}$ there is a nonnegative density of standard Gaussian
mean one whose smoothing at correlation $r$ exceeds $t$ on mass at least
$c/(t\sqrt{\ln t})$, where $c>0$ is independent of both parameters. The density may vary
with $t$. The witness can be chosen so that its exceedance set is exactly the open ray
$(\sqrt{2\ln t},\infty)$. Hence no bound of the form $o(1/(t\sqrt{\ln t}))$ can hold
uniformly over such densities.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.31(g), p. 378, which asks for a tightness example for the
smoothed-density tail at correlation 1/√2. The threshold-dependent exponential tilts, explicit
uniform lower constant and extension to every fixed interior positive correlation are proved
here; equality in the leading constant of the upper bound is not claimed. -/
theorem smoothed_density_tail_witness : ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Ioo (0:ℝ) 1,
    ∀ t ≥ exp (1/2:ℝ), ∃ f : ℝ → ℝ, (∀ x, 0 ≤ f x) ∧ (∫ x, f x ∂gaussianReal 0 1) = 1 ∧
      let U := fun x => ∫ y, f y ∂gaussianReal (r*x) (1-r^2).toNNReal
      {x | t < U x} = Ioi (sqrt (2*log t)) ∧
        c/(t*sqrt (log t)) ≤ (gaussianReal 0 1).real {x | t < U x} := by
  -- The witness is an exponential tilt of the standard Gaussian density.
  refine ⟨exp (-3/2:ℝ)/(sqrt (2*π)*sqrt 2),by positivity,?_⟩
  intro r hr t ht; let h := sqrt (2*log t); let a := h/r
  have tp := (exp_pos _).trans_le ht; have half := (le_log_iff_exp_le tp).mpr ht
  have logpos : 0<log t := by linarith
  have hs : h^2=2*log t := sq_sqrt (by positivity)
  have hh : 1≤h := by nlinarith only [half,hs,sqrt_nonneg (2*log t)]
  have hp : 0<h := by linarith
  have v : 0<1-r^2 := by nlinarith [mul_pos (sub_pos.mpr hr.2) (by linarith [hr.1] : 0<1+r)]
  let f := fun y => exp (a*y-a^2/2)
  have smooth m σ : (∫ y,f y ∂gaussianReal m σ) = exp (m*a+σ*a^2/2-a^2/2) := by
    have eq y : f y = exp (a*y)*exp (-(a^2/2)) := by dsimp [f]; rw [← exp_add]; congr 1
    simp_rw [eq]; rw [integral_mul_const]
    have mg := congrFun (mgf_fun_id_gaussianReal (μ := m) (v := σ)) a
    change (∫ y,exp (a*y) ∂gaussianReal m σ)=_ at mg; rw [mg,← exp_add]; congr 1
  refine ⟨f,fun _ => (exp_pos _).le,by rw [smooth]; norm_num,?_⟩; intro U
  have calcU x : U x=exp (h*x-h^2/2) := by
    dsimp only [U]; rw [smooth,Real.coe_toNNReal _ v.le]
    congr 1; dsimp only [a]; field_simp [hr.1.ne']; ring
  have event : {x | t<U x}=Ioi h := by
    ext x; change t<U x ↔ h<x; rw [calcU, ← log_lt_iff_lt_exp tp]
    have same : h*h<h*x ↔ h<x := mul_lt_mul_iff_right₀ hp
    rw [← same]
    constructor <;> intro h' <;> nlinarith only [hs,h']
  refine ⟨event,?_⟩; rw [event]; apply le_trans _ (tailInterval hh)
  rw [show -h^2/2= -log t by linarith,exp_neg (log t),exp_log tp]; dsimp only [h]
  rw [sqrt_mul (by norm_num : (0:ℝ)≤2) (log t)]; exact le_of_eq (by ring)

end MathlibExt.Complexity
