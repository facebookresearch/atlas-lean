/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **An interior peak of relative residual variance identifies a two-rate survival mixture.**
Let $f<s$ be the fast and slow exponential means and $o$ the initial slow-to-fast odds.
Conditioning on survival to age $t$ multiplies those odds by $\exp((1/f-1/s)t)$.
If $0<o<f/s$, the squared coefficient of variation of the remaining lifetime has a
unique maximum at a positive age. Knowing the slow mean, that age and the peak height
identifies the fast mean and the initial odds. This uses residual variability, not
an unconditional moment or a restart decision.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 8.24, p. 214, relates resampling to conditional variance.
The inverse from the interior maximum of squared relative residual variation is proved here. -/
theorem residual_variation_peak_inverse (f s o : ℝ) (pf : 0 < f) (fs : f < s) (po : 0 < o)
    (small : o < f / s) :
    let W := fun f s o t : ℝ => o*exp ((1/f-1/s)*t)
    let CV := fun f s x : ℝ => 2*((f^2+x*s^2)/(1+x))/((f+x*s)/(1+x))^2-1
    let time := fun f s o : ℝ => log (f/(s*o))/(1/f-1/s)
    let peak := fun f s : ℝ => (f+s)^2/(2*f*s)-1
    0<time f s o ∧ (∀ t : ℝ,CV f s (W f s o t)≤peak f s ∧
      (CV f s (W f s o t)=peak f s ↔ t=time f s o)) ∧
      ∀ F O : ℝ,0<F → F<s → 0<O →
        ((peak F s=peak f s ∧ time F s O=time f s o) ↔ F=f ∧ O=o) := by
  intro W CV time peak; have ps := pf.trans fs
  have rate : 0<1/f-1/s := sub_pos.mpr (one_div_lt_one_div_of_lt pf fs)
  have maxT : 0<time f s o := by
    apply div_pos _ rate; apply log_pos; apply (one_lt_div (mul_pos ps po)).mpr
    have h := (lt_div_iff₀ ps).mp small; linarith only [h]
  have wmax : W f s o (time f s o)=f/s := by
    have e : (1/f-1/s)*time f s o=log (f/(s*o)) := by
      dsimp only [time]; rw [mul_comm,div_mul_cancel₀ _ rate.ne']
    dsimp only [W]; rw [e,exp_log (div_pos pf (mul_pos ps po))]; field_simp
  have inj : Function.Injective (W f s o) := by
    intro i j h; change o*exp (_*i)=o*exp (_*j) at h
    exact mul_left_cancel₀ rate.ne' (exp_injective (mul_left_cancel₀ po.ne' h))
  have val x (px : 0<x) : peak f s-CV f s x=
      (s-f)^2*(s*x-f)^2/(2*f*s*(f+x*s)^2) := by
    have a := add_pos one_pos px; have b := add_pos pf (mul_pos px ps)
    dsimp only [peak,CV]; field_simp [pf.ne',ps.ne',a.ne',b.ne']; ring
  refine ⟨maxT,fun t => ?_,?_⟩
  · let x := W f s o t; have px : 0<x := mul_pos po (exp_pos _)
    have h := val x px; have den : 0<2*f*s*(f+x*s)^2 := by positivity
    have g := div_nonneg (mul_nonneg (sq_nonneg (s-f)) (sq_nonneg (s*x-f))) den.le
    refine ⟨by change CV f s x≤_; linarith only [g,h],?_⟩
    constructor
    · intro eq; change CV f s x=_ at eq; rw [eq,sub_self] at h
      have n := (div_eq_zero_iff.mp h.symm).resolve_right den.ne'
      have e := (mul_eq_zero.mp n).resolve_left (sq_pos_of_pos (sub_pos.mpr fs)).ne'
      apply inj; rw [wmax]; apply (eq_div_iff ps.ne').mpr
      have v := (sq_eq_zero_iff.mp e); change x*s=f; linarith only [v]
    · rintro rfl; have z := val (W f s o (time f s o)) (mul_pos po (exp_pos _))
      rw [wmax] at z ⊢; have eq : s*(f/s)-f=0 := by field_simp; ring
      rw [eq] at z
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_div] at z
      linarith only [z]
  · intro F O pF lt pO; constructor
    · rintro ⟨h,k⟩; dsimp only [peak] at h
      have h' : (F+s)^2/(2*F*s)=(f+s)^2/(2*f*s) := by linarith only [h]
      have z := (div_eq_div_iff (by positivity : 2*F*s≠0) (by positivity : 2*f*s≠0)).mp h'
      have root : (F-f)*(F*f-s^2)=0 := by
        apply mul_left_cancel₀ (by positivity : 2*s≠0); linear_combination z
      have less : F*f<s^2 := by
        nlinarith only [mul_lt_mul_of_pos_right lt pf,mul_lt_mul_of_pos_left fs ps]
      have FF := sub_eq_zero.mp ((mul_eq_zero.mp root).resolve_right (sub_ne_zero.mpr less.ne))
      subst F
      dsimp only [time] at k; have l := (div_left_inj₀ rate.ne').mp k
      have zz := congrArg exp l
      rw [exp_log (div_pos pf (mul_pos ps pO)),exp_log (div_pos pf (mul_pos ps po))] at zz
      have mm := (div_eq_div_iff (mul_pos ps pO).ne' (mul_pos ps po).ne').mp zz
      exact ⟨rfl,(mul_left_cancel₀ ps.ne' (mul_left_cancel₀ pf.ne' mm)).symm⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩

end MathlibExt.Probability
