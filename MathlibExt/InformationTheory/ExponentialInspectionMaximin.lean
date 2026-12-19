/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **A maximin inspection time for a one-bit exponential lifetime reading.**
Observe whether an exponential lifetime exceeds time $t>0$. At rate $r$, the Fisher
information for log rate is $J(rt)=(rt)^2/(e^{rt}-1)$. If the nominal rate is either $a$
or $2a$, the unique inspection time maximizing the smaller of the two informations is
$\log(3)/a$. At that time both informations equal $(\log 3)^2/2$. Earlier inspections are
limited by the smaller rate, later ones by the larger rate.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330 (exponential observations with two rates).
Proved here: the two-rate maximin design for a survival bit under log-rate perturbations.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem exponential_inspection_maximin (a : ℝ) (ha : 0 < a) :
    let J := fun x : ℝ => x^2/(exp x-1)
    let l := log 3; let t₀ := l/a
    (∀ r t : ℝ,0<r → 0<t → let p := exp (-r*t)
      HasDerivAt (fun e : ℝ => exp (-(r*exp e)*t)) (-r*t*p) 0 ∧
        (-r*t*p)^2/(p*(1-p))=J (r*t)) ∧
      (∀ t>0, J (2*(a*t))/J (a*t)=4/(exp (a*t)+1)) ∧
      J (a*t₀)=l^2/2 ∧ J (2*(a*t₀))=l^2/2 ∧ ∀ t>0,
      min (J (a*t)) (J (2*(a*t)))≤l^2/2 ∧
      (min (J (a*t)) (J (2*(a*t)))=l^2/2 ↔ t=t₀) := by
  intro J l t₀
  have lp : 0<l := log_pos (by norm_num); have el : exp l=3 := exp_log (by norm_num)
  have l1 : 1<l := exp_lt_exp.mp (by rw [el]; exact exp_one_lt_three)
  have deriv x (xp : 0<x) : HasDerivAt J (x*(2*(exp x-1)-x*exp x)/(exp x-1)^2) x := by
    have z := ((hasDerivAt_id x).pow 2).div ((hasDerivAt_exp x).sub_const 1)
      (sub_pos.mpr (one_lt_exp_iff.mpr xp)).ne'
    convert z using 1
    · rfl
    · simp; ring
  have inc : StrictMonoOn J (Ioc 0 l) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      (fun z hz => (deriv z hz.1).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Ioc] at hx; rw [(deriv x hx.1).deriv]
    have ex := exp_pos x; have ub : exp x<3 := el ▸ exp_lt_exp.mpr hx.2
    have lb := one_lt_exp_iff.mpr hx.1
    have sinh := self_lt_sinh_iff.mpr hx.1; rw [sinh_eq,exp_neg] at sinh
    have sx : 2*x*exp x<(exp x)^2-1 := by
      have z := mul_lt_mul_of_pos_right sinh ex; field_simp [ex.ne'] at z; linarith only [z]
    have poly := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr lb).le (sub_neg.mpr ub).le
    exact div_pos (mul_pos hx.1 (by nlinarith only [sx,poly])) (sq_pos_of_pos (sub_pos.mpr lb))
  have dec : StrictAntiOn J (Ici (2*l)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (fun z hz =>
      (deriv z (by linarith only [show 2*l≤z from hz,lp])).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Ici] at hx; have xp : 0<x := by linarith only [show 2*l<x from hx,lp]
    rw [(deriv x xp).deriv]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (sub_pos.mpr (one_lt_exp_iff.mpr xp)))
    apply mul_neg_of_pos_of_neg xp
    nlinarith only [mul_pos (exp_pos x) (show 0<x-2 by linarith only [show 2*l<x from hx,l1])]
  have dbl (x : ℝ) : exp (2*x)=exp x*exp x := by rw [two_mul,exp_add]
  have atL : J l=l^2/2 := by dsimp only [J]; rw [el]; norm_num
  have at2 : J (2*l)=l^2/2 := by dsimp only [J]; rw [dbl,el]; ring
  have time : a*t₀=l := by dsimp only [t₀]; field_simp
  refine ⟨?_,?_,by rw [time,atL],by rw [time,at2],?_⟩
  · intro r t rp tp p; constructor
    · convert ((((hasDerivAt_exp (0:ℝ)).const_mul r).neg.mul_const t).exp) using 1; simp [p]; ring
    · dsimp only [p,J]; rw [show -r*t= -(r*t) by ring,exp_neg]
      have up := one_lt_exp_iff.mpr (mul_pos rp tp)
      have den : 1-(exp (r*t))⁻¹=(exp (r*t)-1)/exp (r*t) := by field_simp
      rw [den]; field_simp [(sub_pos.mpr up).ne']
  · intro t tp; dsimp only [J]; rw [dbl]; have z := one_lt_exp_iff.mpr (mul_pos ha tp)
    rw [show exp (a*t)*exp (a*t)-1=(exp (a*t)-1)*(exp (a*t)+1) by ring]
    field_simp [(sub_pos.mpr z).ne']; ring
  · intro t tp; rcases lt_trichotomy (a*t) l with before|eq|after
    · have lt := inc ⟨mul_pos ha tp,before.le⟩ ⟨lp,le_rfl⟩ before; rw [atL] at lt
      have val := (min_le_left (J (a*t)) (J (2*(a*t)))).trans_lt lt
      exact ⟨val.le,iff_of_false val.ne (by
        intro e; rw [e,time] at before; exact lt_irrefl _ before)⟩
    · have e : t=t₀ := mul_left_cancel₀ ha.ne' (eq.trans time.symm); simp [atL,at2,e,time]
    · have lt := dec (show 2*l∈Ici (2*l) from le_rfl)
        (show 2*(a*t)∈Ici (2*l) by change 2*l≤2*(a*t); linarith only [after])
        (by linarith only [after])
      rw [at2] at lt; have val := (min_le_right (J (a*t)) (J (2*(a*t)))).trans_lt lt
      exact ⟨val.le,iff_of_false val.ne (by intro e; rw [e,time] at after; exact lt_irrefl _ after)⟩

end InformationTheory
