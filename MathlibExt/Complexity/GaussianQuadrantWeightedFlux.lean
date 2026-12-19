/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open MeasureTheory Real Filter Set
open scoped Topology

private lemma primitive (v : ℝ) (hv : 0 < v) (b m : ℝ) :
    (∫ y : ℝ in Ioi b,(y-m)*exp (-((y-m)^2)/(2*v))) = v*exp (-((b-m)^2)/(2*v)) := by
  let F y := -v*exp (-((y-m)^2)/(2*v))
  have d y : HasDerivAt F ((y-m)*exp (-((y-m)^2)/(2*v))) y := by
    have a := (((((hasDerivAt_id y).sub_const m).pow 2).neg.div_const (2*v)).exp.const_mul (-v))
    exact a.congr_deriv (by dsimp; field_simp)
  have hi := integrable_mul_exp_neg_mul_sq (b := 1/(2*v)) (by positivity)
  have shifted := (measurePreserving_add_right volume (-m)).integrable_comp_of_integrable hi
  have inte : Integrable (fun y : ℝ => (y-m)*exp (-((y-m)^2)/(2*v))) := by
    convert shifted using 1; funext y; dsimp; congr 1; · ring
  have grow := (tendsto_pow_atTop (show (2:ℕ)≠0 by decide)).comp
    (tendsto_atTop_add_const_right atTop (-m) tendsto_id)
  have decay := grow.atTop_div_const (by positivity : 0<2*v)
  have lim := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp decay)
  have lf : Tendsto F atTop (𝓝 0) := by
    simpa [F,sub_eq_add_neg,Function.comp_def,neg_div] using lim.const_mul (-v)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => d y) inte.integrableOn lf]; dsimp [F]; ring

/-- **Two weighted Gaussian tail integrations give the density at the threshold corner.**
For $|r|<1$ let $g_r$ be the unit-marginal bivariate normal density with correlation $r$
and put $v=1-r^2$. First integrate in $y>b$, then in $x>a$. Weighting the density by
$(y-rx)(x-rb)$ gives integral $v^2g_r(a,b)$. The diagonal specializes to
$v^{3/2}\exp(-a^2/(1+r))/(2\pi)$. The weights are signed, and the order of integration is specified.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.24(b), equation (9.17), p. 274, which asks for a weighted
double integral at equal thresholds. The iterated integral identity with independently chosen
real thresholds is proved here. No joint-tail comparison is needed or claimed. -/
theorem gaussian_quadrant_weighted_flux {r : ℝ} (hr : |r| < 1) (a b : ℝ) :
    let v := 1-r^2
    let K := 1/(2*π*sqrt v)
    let g := fun x y : ℝ => K*exp (-(x^2-2*r*x*y+y^2)/(2*v))
    let J := fun s t : ℝ => ∫ x in Ioi s, ∫ y in Ioi t,(y-r*x)*(x-r*t)*g x y
    (∀ x, (∫ y in Ioi b,(y-r*x)*g x y)=v*g x b) ∧ J a b=v^2*g a b ∧
      J a a=v*sqrt v*exp (-a^2/(1+r))/(2*π) := by
  intro v K g J
  have vp : 0<v := by
    dsimp [v]; nlinarith only [mul_pos (sub_pos.mpr (abs_lt.mp hr).2)
      (show 0<1+r by linarith [(abs_lt.mp hr).1])]
  have fact x y : g x y=(K*exp (-x^2/2))*exp (-((y-r*x)^2)/(2*v)) := by
    dsimp only [g]; rw [mul_assoc K,← exp_add]; congr 2
    field_simp [vp.ne']; dsimp only [v]; ring
  have flip x y : g x y=g y x := by dsimp only [g]; congr 3; ring
  have one x t : (∫ y in Ioi t,(y-r*x)*g x y)=v*g x t := by
    have e y : (y-r*x)*g x y=(K*exp (-x^2/2))*((y-r*x)*exp (-((y-r*x)^2)/(2*v))) := by
      rw [fact]; ring
    simp_rw [e]; rw [integral_const_mul,primitive v vp,fact]; ring
  have two s t : J s t=v^2*g s t := by
    have e x y : (y-r*x)*(x-r*t)*g x y=(x-r*t)*((y-r*x)*g x y) := by ring
    dsimp only [J]; simp_rw [e,integral_const_mul,one]
    have f x : (x-r*t)*(v*g x t)=v*((x-r*t)*g t x) := by rw [flip x t]; ring
    simp_rw [f]; rw [integral_const_mul,one,flip t s]; ring
  refine ⟨fun x => one x b,two a b,?_⟩; rw [two]; dsimp only [g,K]
  have ew : -(a^2-2*r*a*a+a^2)/(2*v)= -a^2/(1+r) := by
    have rp : 0<1+r := by linarith [(abs_lt.mp hr).1]
    field_simp [rp.ne',vp.ne']; dsimp only [v]; ring
  rw [ew]; field_simp [(sqrt_pos.mpr vp).ne']; rw [sq_sqrt vp.le]

end MathlibExt.Complexity
