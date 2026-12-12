/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open ProbabilityTheory Real

/-- **The largest log-density curvature of an equal Gaussian shift mixture occurs at zero.**
For means $\pm a$ and positive variance $v$, the log of the averaged density has second
derivative $-1/v+(a/v)^2/\cosh^2(ax/v)$. Its curvature is nonpositive at every point
exactly when $a^2\le v$. No distinctness or sign assumption on the shifts is necessary.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the standard normal density. For an
equal mixture of shifts ±a at common positive variance v, the exact second derivative of the log
density, its largest value and the criterion for its nonpositivity at all points are proved
here. -/
theorem gaussian_mixture_log_curvature (a : ℝ) (v : NNReal) (hv : v ≠ 0) :
    let L := fun x : ℝ => log ((gaussianPDFReal a v x+gaussianPDFReal (-a) v x)/2)
    let C := fun x : ℝ => deriv (deriv L) x
    (∀ x,C x= -1/v+(a/v)^2/(cosh (a*x/v))^2) ∧
      IsGreatest (Set.range C) ((a^2-v)/v^2) ∧ ((∀ x,C x≤0) ↔ a^2≤v) := by
  intro L C
  let u := (v:ℝ); let b := a/u; let c := (sqrt (2*π*u))⁻¹
  have vp : 0<u := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have cp : 0<c := by dsimp [c]; positivity
  have form x : L x=log c-(x^2+a^2)/(2*u)+log (cosh (b*x)) := by
    let d := -(x^2+a^2)/(2*u)
    have pos : gaussianPDFReal a v x=c*exp d*exp (b*x) := by
      change c*exp (_)=_; rw [mul_assoc,←exp_add]; congr 2; dsimp only [b,d]; ring
    have neg : gaussianPDFReal (-a) v x=c*exp d*exp (-(b*x)) := by
      change c*exp (_)=_; rw [mul_assoc,←exp_add]; congr 2; dsimp only [b,d]; ring
    dsimp only [L]; rw [pos,neg,←mul_add,
      show c*exp d*(exp (b*x)+exp (-(b*x)))/2=c*exp d*cosh (b*x) by rw [cosh_eq]; ring]
    rw [log_mul (mul_pos cp (exp_pos _)).ne' (cosh_pos _).ne',
      log_mul cp.ne' (exp_pos _).ne',log_exp]; dsimp only [d]; ring
  have db x : HasDerivAt (fun x : ℝ => b*x) b x := by simpa using (hasDerivAt_id x).const_mul b
  let D := fun x : ℝ => -x/u+b*sinh (b*x)/cosh (b*x)
  have first x : HasDerivAt L (D x) x := by
    rw [funext form]
    have quad := (((hasDerivAt_id x).pow 2).add_const (a^2)).div_const (2*u)
    have h := ((hasDerivAt_const x (log c)).sub quad).add
      (((hasDerivAt_cosh (b*x)).comp x (db x)).log (cosh_pos _).ne')
    apply h.congr_deriv; dsimp [D]; field_simp; ring
  have second x : C x= -1/u+b^2/(cosh (b*x))^2 := by
    dsimp only [C]; rw [funext (fun x => (first x).deriv)]
    have sh := ((hasDerivAt_sinh (b*x)).comp x (db x)).const_mul b
    have h := ((hasDerivAt_id x).neg.div_const u).add ((sh.div
      ((hasDerivAt_cosh (b*x)).comp x (db x)) (cosh_pos _).ne'))
    change deriv D x=_; rw [show deriv D x=_ from h.deriv]; dsimp only [Function.comp_apply]
    field_simp [(cosh_pos (b*x)).ne',vp.ne']
    linear_combination (u*b^2)*(cosh_sq_sub_sinh_sq (b*x))
  have formula x : C x= -1/v+(a/v)^2/(cosh (a*x/v))^2 := by rw [second]; dsimp [b,u]; ring_nf
  have at0 : C 0=(a^2-u)/u^2 := by rw [second]; simp [b]; field_simp; ring
  have le x : C x ≤ (a^2-u)/u^2 := by
    rw [←at0,second,second]; simp only [mul_zero,cosh_zero,one_pow,div_one,add_le_add_iff_left]
    apply div_le_self (sq_nonneg _); nlinarith only [one_le_cosh (b*x),sq_nonneg (cosh (b*x)-1)]
  refine ⟨formula,⟨⟨0,at0⟩,fun _ ⟨x,eq⟩ => eq ▸ le x⟩,?_⟩
  constructor
  · intro h; have e := h 0; rw [at0] at e
    have le := (div_le_iff₀ (sq_pos_of_pos vp)).mp e; linarith only [le]
  · intro h x; apply (le x).trans
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg _)

end MathlibExt.Probability
