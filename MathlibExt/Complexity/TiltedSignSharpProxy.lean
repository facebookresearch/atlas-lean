/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

private lemma tiltRatio : StrictAntiOn (fun x : ℝ => tanh x/x) (Ioi 0) := by
  let R := fun x : ℝ => sinh x/(x*cosh x)
  have der x (hx : 0<x) : HasDerivAt R
      ((cosh x*(x*cosh x)-sinh x*(cosh x+x*sinh x))/(x*cosh x)^2) x := by
    convert (hasDerivAt_sinh x).div ((hasDerivAt_id x).mul (hasDerivAt_cosh x))
      (mul_ne_zero hx.ne' (cosh_pos _).ne') using 1 <;> first | rfl | simp
  have down : StrictAntiOn R (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    · exact fun x hx => (der x hx).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Ioi] at hx; rw [(der x hx).deriv]
      apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (mul_pos hx (cosh_pos _)))
      have s := self_lt_sinh_iff.mpr (mul_pos two_pos hx); rw [sinh_two_mul] at s
      nlinarith only [s,congrArg (fun y : ℝ => x*y) (cosh_sq_sub_sinh_sq x)]
  convert down using 1; funext x; rw [tanh_eq_sinh_div_cosh]; dsimp only [R]; ring

/-- **Optimal centered log-moment bound for one biased sign.**
For $h>0$, give signs $+1,-1$ masses proportional to $e^h,e^{-h}$. Their mean is
$\tanh h$. The centered log moment function is $K(t)=\log(\cosh(h+t)/\cosh h)-t\tanh h$.
The least $b$ such that $K(t)\le b t^2$ for every real $t$ is $\tanh(h)/(2h)$.
Equality for that coefficient occurs precisely at zero and at the nonzero tilt $-2h$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, gives the means and scales of biased signs in a
product law. The sharp exponential-moment proxy and both contact points for one tilted sign are
proved here. -/
theorem tilted_sign_sharp_proxy (h : ℝ) (hh : 0 < h) :
    let b := tanh h/(2*h)
    let K := fun t => log (cosh (h+t)/cosh h)-t*tanh h
    (∀ t,K t≤b*t^2 ∧ (K t=b*t^2 ↔ t=0 ∨ t= -2*h)) ∧
      IsLeast {z : ℝ | ∀ t,K t≤z*t^2} b ∧ ∀ t,
        log ((exp h*exp (t*(1-tanh h))+exp (-h)*exp (t*(-1-tanh h)))/(exp h+exp (-h)))=K t := by
  intro b K
  let A := fun x : ℝ => log (cosh x)-b*x^2
  have bh : 2*b*h=tanh h := by dsimp only [b]; field_simp
  have der x : HasDerivAt A (tanh x-2*b*x) x := by
    convert ((hasDerivAt_cosh x).log (cosh_pos _).ne').sub
      (((hasDerivAt_id x).pow 2).const_mul b) using 1 <;>
      first | rfl | (simp [tanh_eq_sinh_div_cosh]; ring)
  have inc : StrictMonoOn A (Icc 0 h) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun x _ => (der x).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx; rw [(der x).deriv]; apply sub_pos.mpr
      have z := (div_lt_div_iff₀ hh hx.1).mp (tiltRatio hx.1 hh hx.2)
      nlinarith only [z,congrArg (fun t : ℝ => t*x) bh,mul_pos hh (show 0<1 by norm_num)]
  have dec : StrictAntiOn A (Ici h) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · exact fun x _ => (der x).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Ici] at hx; rw [(der x).deriv]; apply sub_neg.mpr
      have z := (div_lt_div_iff₀ (hh.trans hx) hh).mp (tiltRatio hh (hh.trans hx) hx)
      apply (mul_lt_mul_iff_left₀ hh).mp
      nlinarith only [z,congrArg (fun t : ℝ => t*x) bh]
  have compare x (hx : 0≤x) (ne : x≠h) : A x<A h := by
    rcases lt_or_gt_of_ne ne with l|r
    · exact inc ⟨hx,l.le⟩ ⟨hh.le,le_rfl⟩ l
    · exact dec le_rfl r.le r
  have even x : A |x|=A x := by
    rcases le_or_gt 0 x with l|r
    · rw [abs_of_nonneg l]
    · simp [A,abs_of_neg r]
  have key t : K t-b*t^2=A (h+t)-A h := by
    dsimp only [K,A]; rw [log_div (cosh_pos _).ne' (cosh_pos _).ne']
    nlinarith only [congrArg (fun x : ℝ => t*x) bh]
  have all t : K t≤b*t^2 ∧ (K t=b*t^2 ↔ t=0 ∨ t= -2*h) := by
    by_cases e : |h+t|=h
    · have z : K t=b*t^2 := sub_eq_zero.mp (by rw [key,←even (h+t),e,sub_self])
      refine ⟨z.le,⟨fun _ => ?_,fun _ => z⟩⟩
      rcases le_or_gt 0 (h+t) with l|r
      · rw [abs_of_nonneg l] at e; left; linarith
      · rw [abs_of_neg r] at e; right; linarith
    · have l := compare |h+t| (abs_nonneg _) e; rw [even] at l
      have s : K t<b*t^2 := by linarith only [key t,l]
      refine ⟨s.le,⟨fun eq => (s.ne eq).elim,?_⟩⟩
      rintro (rfl|rfl) <;> exfalso <;> apply e
      · simp [abs_of_pos hh]
      · rw [show h+ -2*h= -h by ring,abs_neg,abs_of_pos hh]
  refine ⟨all,⟨fun t => (all t).1,?_⟩,?_⟩
  · intro z hz; have q := hz (-2*h); rw [(all _).2.mpr (Or.inr rfl)] at q
    exact le_of_mul_le_mul_right q (sq_pos_of_ne_zero (by linarith only [hh]))
  · intro t
    have e : exp h*exp (t*(1-tanh h))+exp (-h)*exp (t*(-1-tanh h))=
        (exp (h+t)+exp (-(h+t)))*exp (-t*tanh h) := by
      rw [add_mul,←exp_add,←exp_add,←exp_add,←exp_add]; congr 2 <;> ring
    have ratio : (exp (h+t)+exp (-(h+t)))/(exp h+exp (-h))=cosh (h+t)/cosh h := by
      rw [cosh_eq,cosh_eq]; field_simp [(add_pos (exp_pos h) (exp_pos (-h))).ne']
    rw [e,mul_div_right_comm,ratio,log_mul (div_pos (cosh_pos _) (cosh_pos _)).ne'
      (exp_pos _).ne',log_exp]; dsimp only [K]; ring

end MathlibExt.Probability
