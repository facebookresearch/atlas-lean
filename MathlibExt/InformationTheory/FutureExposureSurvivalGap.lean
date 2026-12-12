/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace InformationTheory
open Real MeasureTheory Set

/-- **Classifying lifetimes by later exposure creates a spurious survival gap with a unique peak.**
Let independent exposure and death clocks have respective rates $a,b>0$. Compare lifetimes
according to whether exposure came before death, without changing the death rate at exposure.
The two groups have different survival curves even under this null model. Their gap has its
unique maximum at $\log(1+a/b)/a$, at which its height is the ordinary death survivor.
Consequently the exposure fraction and the time of the observed peak identify both clock rates.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330 (exponential rate laws).
Proved here: the shape and inverse of the apparent survival advantage under future grouping.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem future_exposure_survival_gap (a b : ℝ) (ap : 0 < a) (bp : 0 < b) :
    let p := a/(a+b); let m := log (1+a/b)/a
    let yes := fun t : ℝ => (∫ x in Ioi t,b*exp (-b*x)*(1-exp (-a*x)))/p
    let no := fun t : ℝ => (∫ x in Ioi t,b*exp (-b*x)*exp (-a*x))/(1-p)
    let gap := fun t => yes t-no t
    yes 0=1 ∧ no 0=1 ∧ 0<m ∧ (∀ t,no t=exp (-(a+b)*t) ∧
      gap t=(a+b)/a*exp (-b*t)*(1-exp (-a*t))) ∧ gap m=exp (-b*m) ∧
      (∀ t : ℝ,t≠m → gap t<gap m) ∧ a= -log (1-p)/m ∧ b=a*(1-p)/p := by
  intro p m yes no gap
  have ab := add_pos ap bp
  have comp : 1-p=b/(a+b) := by dsimp only [p]; field_simp; ring
  have nz : p≠0 := (div_pos ap ab).ne'
  have expTwo x : exp (-b*x)*exp (-a*x)=exp (-(a+b)*x) := by rw [←exp_add]; congr 1; ring
  have tail c (cp : 0<c) t : (∫ x in Ioi t,exp (-c*x))=exp (-c*t)/c := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr cp)]; ring
  have N t : no t=exp (-(a+b)*t) := by
    dsimp only [no]; simp_rw [mul_assoc,expTwo]; rw [integral_const_mul,tail _ ab,comp]; field_simp
  have Y t : yes t=(exp (-b*t)-b*exp (-(a+b)*t)/(a+b))/p := by
    dsimp only [yes]; have row x : b*exp (-b*x)*(1-exp (-a*x))=
        b*exp (-b*x)-b*exp (-(a+b)*x) := by rw [←expTwo]; ring
    simp_rw [row]; rw [integral_sub ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr bp) t).const_mul b)
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ab) t).const_mul b),integral_const_mul,
      integral_const_mul,tail _ bp,tail _ ab]; field_simp
  have form t : gap t=(a+b)/a*exp (-b*t)*(1-exp (-a*t)) := by
    dsimp only [gap]; rw [Y,N,←expTwo]; dsimp only [p]; field_simp; ring
  have pos : 1<1+a/b := by linarith only [div_pos ap bp]
  have mp : 0<m := div_pos (log_pos pos) ap
  have peak : exp (a*m)=1+a/b := by
    dsimp only [m]; rw [mul_div_cancel₀ _ ap.ne',exp_log (by linarith)]
  have hm : exp (-a*m)=b/(a+b) := by rw [neg_mul,exp_neg,peak]; field_simp; ring
  have der t : HasDerivAt gap (((a+b)/a)*exp (-b*t)*(a+b-b*exp (a*t))*exp (-a*t)) t := by
    have f : gap=fun x => (a+b)/a*exp (-b*x)*(1-exp (-a*x)) := funext form; rw [f]
    have ev (c : ℝ) := ((hasDerivAt_id t).const_mul (-c)).exp
    convert (((ev b).const_mul ((a+b)/a)).mul ((ev a).const_sub 1)) using 1
    · rfl
    · have cancel : exp (a*t)*exp (-a*t)=1 := by rw [←exp_add,show a*t+ -a*t=0 by ring,exp_zero]
      simp only [id_eq,mul_one]; linear_combination -((a+b)/a)*exp (-b*t)*b*cancel
  have sign t : a+b-b*exp (a*t)=b*(exp (a*m)-exp (a*t)) := by rw [peak]; field_simp; ring
  have inc : StrictMonoOn gap (Iic m) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic _)
      (fun x _ => (der x).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Iic] at hx; rw [(der x).deriv,sign]
    have less := exp_lt_exp.mpr (mul_lt_mul_of_pos_left hx ap)
    exact mul_pos (mul_pos (mul_pos (div_pos ab ap) (exp_pos _))
      (mul_pos bp (sub_pos.mpr less))) (exp_pos _)
  have dec : StrictAntiOn gap (Ici m) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun x _ => (der x).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Ici] at hx; rw [(der x).deriv,sign]
    have less := exp_lt_exp.mpr (mul_lt_mul_of_pos_left hx ap)
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (div_pos ab ap) (exp_pos _))
      (mul_neg_of_pos_of_neg bp (sub_neg.mpr less))) (exp_pos _)
  refine ⟨?_,by rw [N]; simp,mp,fun t => ⟨N t,form t⟩,?_,?_,?_,?_⟩
  · rw [Y]; simp only [mul_zero,exp_zero,mul_one]; dsimp only [p]; field_simp; ring
  · rw [form,hm]; field_simp; ring
  · intro t ne; rcases lt_or_gt_of_ne ne with l|r
    · exact inc l.le le_rfl l
    · exact dec le_rfl r.le r
  · rw [comp,←hm,log_exp]; field_simp
  · rw [comp]; dsimp only [p]; field_simp

end InformationTheory
