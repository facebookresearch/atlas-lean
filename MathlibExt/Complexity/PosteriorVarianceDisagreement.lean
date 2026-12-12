/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Two reciprocal evidence strengths maximize posterior-variance disagreement.**
Express the two updated odds as $kx$ and $x/k$, with $k>1$ fixed. Let the loss be the
squared difference of the two posterior Bernoulli variances, not the variance of a sum.
It has exactly two maximizers, reciprocal in $x$. The intermediate variable $y=x+1/x$
has a unique interior maximizer given below. Centered evidence $x=1$ has zero loss.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, asks for identities for the variance of a sign
variable. The extremizers of variance disagreement after a common evidence update are proved
here. -/
theorem posterior_variance_disagreement (k : ℝ) (sep : 1 < k) :
    let V := fun o : ℝ => o/(1+o)^2
    let loss := fun x : ℝ => (V (x*k)-V (x/k))^2
    let s := k+1/k; let z := (s+sqrt (s^2+32))/2
    let u := (z+sqrt (z^2-4))/2
    loss 1=0 ∧ 1<u ∧ loss u=loss (1/u) ∧ 0<loss u ∧
      ∀ x>0,loss x≤loss u ∧ (loss x=loss u ↔ x=u ∨ x=1/u) := by
  intro V loss s z u
  have pk : 0<k := by linarith only [sep]
  have ps : 2<s := by
    dsimp only [s]; apply lt_add_of_sub_left_lt; apply (lt_div_iff₀ pk).mpr
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr sep.ne')]
  have discr := sq_sqrt (show 0≤s^2+32 by positivity)
  have pos := sqrt_pos.mpr (show 0<s^2+32 by positivity)
  have pz : 2<z := by
    have bigger : s<sqrt (s^2+32) := by nlinarith only [discr,pos,ps,sq_nonneg (s-sqrt (s^2+32))]
    dsimp only [z]; linarith only [ps,bigger]
  have zero : z^2-s*z-8=0 := by dsimp only [z]; linear_combination discr/4
  have gt : 0<z^2-4 := by nlinarith only [mul_pos (sub_pos.mpr pz) (by linarith only [pz] : 0<z+2)]
  have disc := sq_sqrt gt.le
  have pu : 1<u := by dsimp only [u]; linarith only [pz,sqrt_nonneg (z^2-4)]
  have pu0 : 0<u := by linarith only [pu]
  have quad : u^2-z*u+1=0 := by dsimp only [u]; linear_combination disc/4
  let f := fun y : ℝ => (y^2-4)/(y+s)^4
  let y := fun x : ℝ => x+1/x
  let A := (k-1/k)^2
  have pA : 0<A := by
    apply sq_pos_of_pos; apply sub_pos.mpr; apply (div_lt_iff₀ pk).mpr
    nlinarith only [sep,sq_nonneg (k-1)]
  have form x (px : 0<x) : loss x=A*f (y x) := by
    dsimp only [loss,V,A,f,y,s]; field_simp; ring
  have yu : y u=z := by dsimp only [y]; field_simp; linear_combination quad
  have inv : y (1/u)=z := by dsimp only [y] at yu ⊢; simpa [add_comm] using yu
  have base x (px : 0<x) : 2≤y x := by
    change 2≤x+1/x; rw [←sub_le_iff_le_add',le_div_iff₀ px]; nlinarith only [sq_nonneg (x-1)]
  have zs : s<z := by
    apply (mul_lt_mul_iff_right₀ (show 0<z by linarith only [pz])).mp; nlinarith only [zero]
  have df t (lo : 2≤t) : HasDerivAt f (-2*(t-z)*(t+z-s)/(t+s)^5) t := by
    have pp : 0<t+s := by linarith only [lo,ps]
    rw [show -2*(t-z)*(t+z-s)= -2*(t^2-s*t-8) by linear_combination 2*zero]
    convert ((hasDerivAt_pow 2 t).sub_const 4).div (((hasDerivAt_id t).add_const s).pow 4)
      (pow_ne_zero _ pp.ne') using 1
    · funext y; rfl
    · dsimp; field_simp [pp.ne']; ring
  have up : StrictMonoOn f (Icc 2 z) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun t ht => (df _ ht.1).continuousAt.continuousWithinAt)
    intro t ht; rw [interior_Icc] at ht; rw [(df _ ht.1.le).deriv]
    apply div_pos _ (pow_pos (by linarith only [ht.1,ps]) _)
    exact mul_pos (mul_pos_of_neg_of_neg (by norm_num) (sub_neg.mpr ht.2))
      (by linarith only [ht.1,zs])
  have down : StrictAntiOn f (Ici z) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun t ht => (df t (pz.le.trans ht)).continuousAt.continuousWithinAt)
    intro t ht; rw [interior_Ici] at ht; change z<t at ht; rw [(df _ (pz.trans ht).le).deriv]
    apply div_neg_of_neg_of_pos _ (pow_pos (by linarith only [ht,pz,ps]) _)
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr ht))
      (by linarith only [ht,pz,zs])
  have top t (lo : 2≤t) : f t≤f z ∧ (f t=f z ↔ t=z) := by
    rcases le_total t z with l|r
    · exact ⟨up.monotoneOn ⟨lo,l⟩ ⟨pz.le,le_rfl⟩ l,up.eq_iff_eq ⟨lo,l⟩ ⟨pz.le,le_rfl⟩⟩
    · exact ⟨down.antitoneOn le_rfl r r,(down.eq_iff_eq r le_rfl).trans eq_comm⟩
  refine ⟨?_,pu,?_,?_,?_⟩
  · rw [form 1 one_pos]; norm_num [y,f]
  · rw [form _ pu0,form _ (div_pos one_pos pu0),yu,inv]
  · rw [form _ pu0,yu]; exact mul_pos pA (div_pos gt (by positivity))
  · intro x px; rw [form _ px,form _ pu0,yu,mul_le_mul_iff_right₀ pA,mul_right_inj' pA.ne']
    have t := top (y x) (base x px); refine ⟨t.1,t.2.trans ?_⟩; constructor
    · intro e; have z1 := e; dsimp only [y] at z1; field_simp at z1
      have roots : (x-u)*(x*u-1)=0 := by linear_combination u*z1-x*quad
      rcases mul_eq_zero.mp roots with l|r
      · exact Or.inl (sub_eq_zero.mp l)
      · exact Or.inr ((eq_div_iff pu0.ne').mpr (sub_eq_zero.mp r))
    · rintro (rfl|rfl) <;> assumption

end MathlibExt.Probability
