/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Real

/-- **Best prevalence for chance-corrected agreement of conditionally independent readers.**
The first reader’s positive probabilities are $a,b$ in two latent classes, the second’s
$c,d$, with $0<a<b<1$ and $0<c<d<1$. Given class, the readings are independent. Let
$L=a(1-c)+(1-a)c$ and $H=b(1-d)+(1-b)d$ be the class-specific disagreement chances.
At prevalence odds $x>0$, Cohen’s kappa is one minus observed over independent-marginal
disagreement. Its unique maximum is attained at odds $s=\sqrt{L/H}$. In reciprocal
kappa the exact excess over that optimum is $H(x-s)^2/(2(b-a)(d-c)x)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up independent observations on finite
spaces. The optimal mixing proportion for chance-corrected agreement of two conditionally
independent readers is proved here. -/
theorem binary_kappa_prevalence (a b c d : ℝ) (pa : 0 < a) (ab : a < b) (b1 : b < 1)
    (pc : 0 < c) (cd : c < d) (d1 : d < 1) :
    let dis := fun u v : ℝ => u*(1-v)+(1-u)*v
    let L := dis a c; let H := dis b d; let B := 2*(b-a)*(d-c)
    let obs := fun x => (L+x*H)/(1+x)
    let ind := fun x => dis ((a+x*b)/(1+x)) ((c+x*d)/(1+x))
    let K := fun x => 1-obs x/ind x
    let s := sqrt (L/H)
    0<s ∧ (∀ x>0,0<K x ∧ K x<1 ∧ 1/K x-1/K s=H*(x-s)^2/(B*x)) ∧
      ∀ x>0,K x≤K s ∧ (K x=K s ↔ x=s) := by
  intro dis L H B obs ind K s
  have pL : 0<L := add_pos (mul_pos pa (sub_pos.mpr (cd.trans d1)))
    (mul_pos (sub_pos.mpr (ab.trans b1)) pc)
  have pH : 0<H := add_pos (mul_pos (pa.trans ab) (sub_pos.mpr d1))
    (mul_pos (sub_pos.mpr b1) (pc.trans cd))
  have pB : 0<B := mul_pos (mul_pos two_pos (sub_pos.mpr ab)) (sub_pos.mpr cd)
  have ps : 0<s := sqrt_pos.mpr (div_pos pL pH)
  have ss : s^2*H=L := (eq_div_iff pH.ne').mp (sq_sqrt (div_pos pL pH).le)
  let Q := fun x => (1+x)*(L+x*H)+B*x
  have pQ x (px : 0<x) : 0<Q x :=
    add_pos (mul_pos (by positivity) (add_pos pL (mul_pos px pH))) (mul_pos pB px)
  have form x (px : 0<x) : K x=B*x/Q x := by
    have pos : 0<1+x := by positivity
    have mass : ind x=Q x/(1+x)^2 := by
      dsimp only [ind,Q,dis,L,H,B]; field_simp [pos.ne']; ring
    dsimp only [K,obs]; rw [mass]; field_simp [pos.ne',(pQ x px).ne']; dsimp only [Q]; ring
  have kp x (px : 0<x) := (form x px).symm ▸ div_pos (mul_pos pB px) (pQ x px)
  have gap x (px : 0<x) : 1/K x-1/K s=H*(x-s)^2/(B*x) := by
    rw [form x px,form s ps]; dsimp only [Q]
    field_simp [pB.ne',ps.ne',px.ne',(pQ s ps).ne',(pQ x px).ne']
    linear_combination (x-s)*ss
  refine ⟨ps,fun x px => ⟨kp x px,?_,gap x px⟩,?_⟩
  · rw [form x px,div_lt_one (pQ _ px)]; dsimp only [Q]
    linarith only [mul_pos (show 0<1+x by positivity) (add_pos pL (mul_pos px pH))]
  · intro x px; have e := gap x px
    have le : 1/K s≤1/K x := by apply sub_nonneg.mp; rw [e]; positivity
    have bound : K x≤K s := (inv_le_inv₀ (kp s ps) (kp x px)).mp (by simpa only [one_div] using le)
    refine ⟨bound,⟨?_,fun h => h ▸ rfl⟩⟩; intro h; rw [h,sub_self] at e
    have z := (div_eq_zero_iff.mp e.symm).resolve_right (mul_pos pB px).ne'
    have zero := (mul_eq_zero.mp z).resolve_left pH.ne'
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp zero)

end MathlibExt.Probability
