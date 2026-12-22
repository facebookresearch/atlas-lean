/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **The outer-to-inner odds of a four-level exponential tilt turn exactly once.**
Translate four ordered scores so they are $-d,0,g,g+h$, with positive gaps and $h>d$. Give
them arbitrary positive baseline masses and tilt exponentially. The odds of occupying
the two outer sites against the two inner ones strictly decrease to one unique minimum
and then strictly increase. The displayed balance equation characterizes its location
for arbitrary positive weights in this unequal-outer-gap regime.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 1.20, p. 29, represents probability laws by cube densities.
The unique interior turn in the odds of two nonconsecutive bins under a tilt is proved here. -/
theorem outer_pair_tilt_turn (a b c e d g extra : ℝ) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
    (pe : 0 < e) (pd : 0 < d) (pg : 0 < g) (more : 0 < extra) :
    let h := d+extra
    let E := fun k t : ℝ => exp (k*t)
    let Y := fun t => (a*E (-d) t+e*E g t*E h t)/(b+c*E g t)
    let n := d*a*b; let m := (d+g)*a*c; let p := (g+h)*e*b; let q := h*e*c
    let F := fun t => p*E h t+q*E g t*E h t-n*E (-d) t*E (-g) t-m*E (-d) t
    ∃ z : ℝ,F z=0 ∧ (∀ t,F t=0 ↔ t=z) ∧ StrictAntiOn Y (Iic z) ∧ StrictMonoOn Y (Ici z) := by
  intro h E Y n m p q F
  have ph : 0<h := add_pos pd more
  have pn : 0<n := by dsimp only [n]; positivity
  have pm : 0<m := by dsimp only [m]; positivity
  have pp : 0<p := by dsimp only [p]; positivity
  have pq : 0<q := by dsimp only [q]; positivity
  have pos k t : 0<E k t := exp_pos _
  have der k t : HasDerivAt (E k) (k*E k t) t := by
    convert ((hasDerivAt_id t).const_mul k).exp using 1 <;> dsimp [E]; ring
  have mono k (pk : 0<k) : StrictMono (E k) := fun _ _ lt =>
    exp_lt_exp.mpr (mul_lt_mul_of_pos_left lt pk)
  have anti k (pk : k<0) : StrictAnti (E k) := fun _ _ lt =>
    exp_lt_exp.mpr (mul_lt_mul_of_neg_left lt pk)
  have inc : StrictMono F := by
    intro u v lt
    have x := mul_lt_mul_of_pos_left (mono h ph lt) pp
    have y := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (mono g pg lt) pq) (pos h v)
    have y' := mul_lt_mul_of_pos_left (mono h ph lt) (mul_pos pq (pos g u))
    have w := mul_lt_mul_of_pos_left (anti (-d) (neg_lt_zero.mpr pd) lt) pm
    have z := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (anti (-d) (neg_lt_zero.mpr pd) lt) pn)
      (pos (-g) u)
    have z' := mul_lt_mul_of_pos_left (anti (-g) (neg_lt_zero.mpr pg) lt) (mul_pos pn (pos (-d) v))
    dsimp only [F]; linarith only [x,y,y',w,z,z']
  let l := -(p+q+1)/(m*d); let r := (n+m+1)/(p*h)
  have neg : l<0 := div_neg_of_neg_of_pos (by linarith only [pp,pq]) (mul_pos pm pd)
  have pr : 0<r := div_pos (by linarith only [pn,pm]) (mul_pos pp ph)
  have el k (pk : 0<k) : E k l≤1 := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos pk.le neg.le)
  have er k (pk : 0<k) : E (-k) r≤1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pk.le) pr.le)
  have small : F l<0 := by
    have y := mul_le_mul (el g pg) (el h ph) (pos h l).le zero_le_one
    have v := add_one_le_exp ((-d)*l); change -d*l+1≤E (-d) l at v
    have scale : m*(-d*l)=p+q+1 := by dsimp only [l]; field_simp
    dsimp only [F]; nlinarith only [mul_le_mul_of_nonneg_left v pm.le,scale,pm,
      mul_le_mul_of_nonneg_left y pq.le,mul_le_mul_of_nonneg_left (el h ph) pp.le,
      mul_pos (mul_pos pn (pos (-d) l)) (pos (-g) l)]
  have large : 0<F r := by
    have y := mul_le_mul (er d pd) (er g pg) (pos (-g) r).le zero_le_one
    have v := add_one_le_exp (h*r); change h*r+1≤E h r at v
    have scale : p*(h*r)=n+m+1 := by dsimp only [r]; field_simp
    dsimp only [F]; nlinarith only [mul_le_mul_of_nonneg_left v pp.le,scale,pp,
      mul_le_mul_of_nonneg_left y pn.le,mul_le_mul_of_nonneg_left (er d pd) pm.le,
      mul_pos (mul_pos pq (pos g r)) (pos h r)]
  have cont : Continuous F := by dsimp only [F,E]; fun_prop
  obtain ⟨z,_,zero⟩ := intermediate_value_Icc (neg.le.trans pr.le) cont.continuousOn
    ⟨small.le,large.le⟩
  have den t : 0<b+c*E g t := add_pos pb (mul_pos pc (pos g t))
  have dy t : deriv Y t=E g t*F t/(b+c*E g t)^2 := by
    have Z := ((((der (-d) t).const_mul a).add (((der g t).const_mul e).mul (der h t))).div
      (((der g t).const_mul c).const_add b) (den t).ne').deriv
    have negE : E (-g) t=(E g t)⁻¹ := by dsimp only [E]; rw [neg_mul,exp_neg]
    dsimp only [F,n,m,p,q]; rw [negE]
    convert Z using 1; dsimp; field_simp [(pos g t).ne']; ring
  have yc : Continuous Y := by dsimp only [Y,E]; fun_prop (disch := intro t; exact (den t).ne')
  refine ⟨z,zero,fun t => ⟨fun e => inc.injective (e.trans zero.symm),fun e => e ▸ zero⟩,?_,?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Iic z) yc.continuousOn
    intro t ht; rw [interior_Iic] at ht; rw [dy]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pos g t) ((inc ht).trans_eq zero))
      (sq_pos_of_pos (den t))
  · apply strictMonoOn_of_deriv_pos (convex_Ici z) yc.continuousOn
    intro t ht; rw [interior_Ici] at ht; rw [dy]
    exact div_pos (mul_pos (pos g t) (zero ▸ inc ht)) (sq_pos_of_pos (den t))

end MathlibExt.Probability
