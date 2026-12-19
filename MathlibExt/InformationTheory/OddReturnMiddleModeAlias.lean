/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Only the middle two-bit mode can hide a sign change in gain-blind odd returns.**
For additive noise on two bits, fix the three nonconstant Walsh magnitudes $a>b>c>0$. When
their sum is below one, all eight sign choices describe positive noise laws. The reference signs are
positive. After $n$ independent noise steps, four times the excess return probability above
one quarter is the sum of the three signed modes raised to the $n$th power. An unknown positive
gain multiplies the excess. A rival agrees at one and three steps only if both models agree,
or if it reverses just the middle sign, rescales the gain by $(a+b+c)/(a-b+c)$, and
$b^2=a^2-ac+c^2$. Each listed fit works.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.12, p. 464, poses a binary additive-noise channel.
Proved here: the complete gain ambiguity for the one- and three-step return readings.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem odd_return_middle_mode_alias (a b c g G x y z : ℝ) (cp : 0 < c) (cb : c < b)
    (ba : b < a) (gp : 0 < g) (Gp : 0 < G) (mag : |x| = a ∧ |y| = b ∧ |z| = c) :
    let R := fun h u v w : ℝ => fun n : ℕ => h*(u^n+v^n+w^n)
    let f := R g a b c; let h := R G x y z
    let same := x=a ∧ y=b ∧ z=c ∧ g=G
    let twin := x=a ∧ y= -b ∧ z=c ∧ b^2=a^2-a*c+c^2 ∧ G*(a-b+c)=g*(a+b+c)
    (f 1=h 1 ∧ f 3=h 3) ↔ same ∨ twin := by
  intro R f h same twin; have bp := cp.trans cb; have ap := bp.trans ba
  let S := a+b+c; let T := a^3+b^3+c^3; let M := T/S
  have sp : 0<S := add_pos (add_pos ap bp) cp
  have mx : M*S=T := div_mul_cancel₀ _ sp.ne'
  have lo : c^2<M := by
    apply (lt_div_iff₀ sp).mpr; dsimp only [S,T]
    nlinarith only [mul_pos ap (sub_pos.mpr ((sq_lt_sq₀ cp.le ap.le).mpr (cb.trans ba))),
      mul_pos bp (sub_pos.mpr ((sq_lt_sq₀ cp.le bp.le).mpr cb))]
  have hi : M<a^2 := by
    apply (div_lt_iff₀ sp).mpr; dsimp only [S,T]
    nlinarith only [mul_pos cp (sub_pos.mpr ((sq_lt_sq₀ cp.le ap.le).mpr (cb.trans ba))),
      mul_pos bp (sub_pos.mpr ((sq_lt_sq₀ bp.le ap.le).mpr ba))]
  have sign (t u : ℝ) (e : |t|=u) : t=u ∨ t= -u := by
    rcases le_total 0 t with q|q
    · left; rwa [abs_of_nonneg q] at e
    · right; rw [abs_of_nonpos q] at e; linarith only [e]
  constructor
  · rintro ⟨one,three⟩; dsimp only [f,h,R] at one three; simp only [pow_one] at one
    have pos : 0<x+y+z := pos_of_mul_pos_right (one ▸ mul_pos gp sp) Gp.le
    have fit : x^3+y^3+z^3=M*(x+y+z) := by
      apply mul_left_cancel₀ Gp.ne'; dsimp only [S,T] at mx
      linear_combination -three+M*one+g*mx.symm
    dsimp only [S,T] at mx
    have forbidA := mul_pos ap (sub_pos.mpr hi); have forbidC := mul_pos cp (sub_pos.mpr lo)
    rcases sign x a mag.1 with e|e <;> rcases sign y b mag.2.1 with j|j <;>
      rcases sign z c mag.2.2 with k|k <;> subst x <;> subst y <;> subst z
    · left; exact ⟨rfl,rfl,rfl,mul_right_cancel₀ sp.ne' one⟩
    · exfalso; nlinarith only [fit,mx,forbidC]
    · right; refine ⟨rfl,rfl,rfl,?_,by linarith only [one]⟩
      have mb : M=b^2 := by apply (mul_right_cancel₀ bp.ne'); linear_combination (mx+fit)/2
      apply (mul_right_cancel₀ (add_pos ap cp).ne'); rw [mb] at mx; linear_combination mx
    · exfalso; nlinarith only [fit,mx,forbidA]
    · exfalso; nlinarith only [fit,mx,forbidA]
    · exfalso; linarith only [pos,ba,cp,cb]
    · exfalso; linarith only [pos,ba,cb,bp]
    · exfalso; linarith only [pos,ap,bp,cp]
  · rintro (⟨xa,yb,zc,e⟩|⟨xa,yb,zc,bend,scale⟩) <;> subst x <;> subst y <;> subst z
    · subst G; exact ⟨rfl,rfl⟩
    · dsimp only [f,h,R]; refine ⟨by simpa only [pow_one,sub_eq_add_neg] using scale.symm,?_⟩
      have sum : a^3+c^3=b^2*(a+c) := by linear_combination -(a+c)*bend
      linear_combination -b^2*scale+(g-G)*sum

end InformationTheory
