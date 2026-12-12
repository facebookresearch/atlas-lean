/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **A three-bit panel has one common odds tilt maximizing nonunanimity.**
Multiply three positive reference odds $a,b,c$ by the same positive number $t$. Under
independence, maximize the probability that both bit values occur. At the unique best
tilt, the product of the tilted odds is strictly between $1/2$ and $2$. A balance
equation determines the tilt, and an exact square gap certifies strict optimality.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, considers independent bits whose coordinate
biases can differ. The unique common odds tilt maximizing the chance of a nonunanimous triple
and its multiplicative bounds is proved here. -/
theorem triple_discordance_tilt (a b c : ℝ) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) :
    let A := a+b+c; let B := a*b+b*c+a*c; let C := a*b*c
    let D := fun t : ℝ => t*(A+B*t)
    let P := fun t : ℝ => 1-(1+C*t^3)/((1+a*t)*(1+b*t)*(1+c*t))
    ∃ h>0, (1/2:ℝ)<C*h^3 ∧ C*h^3<2 ∧ C*h^3*(2*A+B*h)=A+2*B*h ∧
      ∀ t>0,P t≤P h ∧ (P t=P h ↔ t=h) ∧
        h^2*((1+C*t^3)*D h-(1+C*h^3)*D t)=D h*(t-h)^2*(1+C*h^2*t) := by
  intro A B C D P
  have pA : 0<A := by dsimp only [A]; positivity
  have pB : 0<B := by dsimp only [B]; positivity
  have pC : 0<C := by dsimp only [C]; positivity
  let l := ((1/2:ℝ)/C)^((3:ℝ)⁻¹); let u := ((2:ℝ)/C)^((3:ℝ)⁻¹)
  have pl : 0<l := rpow_pos_of_pos (by positivity) _
  have pu : 0<u := rpow_pos_of_pos (by positivity) _
  have lc : l^3=(1/2:ℝ)/C := rpow_inv_natCast_pow (by positivity) (by decide)
  have uc : u^3=2/C := rpow_inv_natCast_pow (by positivity) (by decide)
  have low : C*l^3=1/2 := by rw [lc]; field_simp
  have high : C*u^3=2 := by rw [uc]; field_simp
  have lu : l<u := by
    dsimp only [l,u]; apply rpow_lt_rpow (by positivity) _ (by positivity)
    exact (div_lt_div_iff_of_pos_right pC).mpr (by norm_num)
  let F := fun t : ℝ => C*t^3*(2*A+B*t)-(A+2*B*t)
  have fl : F l<0 := by dsimp only [F]; rw [low]; nlinarith only [mul_pos pB pl]
  have fu : 0<F u := by dsimp only [F]; rw [high]; linarith only [pA]
  have cont : Continuous F := by dsimp only [F]; fun_prop
  obtain ⟨h,⟨lo,hi⟩,zero⟩ := intermediate_value_Icc lu.le cont.continuousOn ⟨fl.le,fu.le⟩
  have lh : l<h := lt_of_le_of_ne lo (by rintro rfl; exact fl.ne zero)
  have hu : h<u := lt_of_le_of_ne hi (by rintro rfl; exact fu.ne' zero)
  have ph := pl.trans lh
  have pd t (pt : 0<t) : 0<D t := mul_pos pt (add_pos pA (mul_pos pB pt))
  have val t (pt : 0<t) : P t=D t/(1+C*t^3+D t) := by
    have rearr : (1+a*t)*(1+b*t)*(1+c*t)=1+C*t^3+D t := by dsimp only [D,A,B,C]; ring
    have positive : 0<1+C*t^3+D t := by have := pd t pt; positivity
    dsimp only [P]; rw [rearr]; field_simp [positive.ne']; ring
  have root := sub_eq_zero.mp zero
  refine ⟨h,ph,low ▸ mul_lt_mul_of_pos_left (pow_lt_pow_left₀ lh pl.le (by decide : 3≠0)) pC,
    high ▸ mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hu ph.le (by decide : 3≠0)) pC,root,?_⟩
  intro t pt; have cert : h^2*((1+C*t^3)*D h-(1+C*h^3)*D t)=D h*(t-h)^2*(1+C*h^2*t) := by
    dsimp only [D]; change C*h^3*(2*A+B*h)=A+2*B*h at root
    linear_combination h*t*(t-h)*root
  have compare : (1+C*h^3)*D t≤(1+C*t^3)*D h := by
    apply sub_nonneg.mp; apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos ph)
    rw [cert]; have := pd h ph; positivity
  have den z (pz : 0<z) : 0<1+C*z^3+D z := by have := pd z pz; positivity
  rw [val t pt,val h ph]; refine ⟨(div_le_div_iff₀ (den _ pt) (den _ ph)).mpr ?_,⟨?_,?_⟩,cert⟩
  · linarith only [compare]
  · intro eq; have z := (div_eq_div_iff (den _ pt).ne' (den _ ph).ne').mp eq
    have v : (1+C*t^3)*D h-(1+C*h^3)*D t=0 := by linear_combination -z
    rw [v,mul_zero] at cert
    have non : 0<1+C*h^2*t := by positivity
    have w := (mul_eq_zero.mp cert.symm).resolve_right non.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp w).resolve_left (pd h ph).ne'))
  · rintro rfl; rfl

end MathlibExt.Probability
