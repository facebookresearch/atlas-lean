/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Small odd majorities in an opposed two-bias mixture

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, majority amplification, pp. 22–23. Vadhan discusses amplification by repeated votes. The
four-panel reconstruction for a shared latent population draw is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.FourOddMajorityMixtureReads

/-- **The first four odd-panel majority means at a conditional signed bias.**
A vote has values minus one and plus one. Conditional on a fixed mean $z$, the
votes in a panel are independent. These four binomial majority polynomials are
listed in increasing panel size: one, three, five and seven.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, majority amplification, pp. 22–23. Vadhan uses majority voting for amplification. This
tuple of small-panel response polynomials is defined here. -/
noncomputable def panels (z : ℝ) := (z,(3*z-z^3)/2,(15*z-10*z^3+3*z^5)/8,
  (35*z-35*z^3+21*z^5-5*z^7)/16)

/-- **Four odd-panel votes identify an opposed two-population mixture.** Draw the
population once per panel, with probability $p$ of a negative mean $a$ and probability
$1-p$ of a positive mean $b$. Both are strictly inside the sign interval. Their
absolute sizes must differ; neither population can have zero weight. If a competing
opposed interior pair has all four of the same mean majority readings, its two
means and its weight are identical. No population label is observed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, majority amplification, pp. 22–23. Vadhan describes voting on repeated trials. The
opposed two-bias finite-panel inverse under a common latent draw is proved here. -/
theorem identify (a b p A B P : ℝ) (bounds : -1 < a ∧ a < 0 ∧ 0 < b ∧ b < 1)
    (alt : -1 < A ∧ A < 0 ∧ 0 < B ∧ B < 1) (mix : 0 < p ∧ p < 1 ∧ 0 < P ∧ P < 1)
    (sep : a ^ 2 ≠ b ^ 2) :
    let read := fun a b p ↦ p • panels a+(1-p) • panels b
    read a b p=read A B P ↔ p=P ∧ a=A ∧ b=B := by
  intro read; obtain ⟨_,na,pb,_⟩ := bounds; obtain ⟨_,nA,pB,_⟩ := alt
  obtain ⟨pp,qp,pP,qP⟩ := mix
  constructor
  · intro obs
    have h := obs;
    simp only [read,panels,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,Prod.mk.injEq] at h
    obtain ⟨e,f,g,k⟩ := h
    let x := a^2; let y := b^2; let u := p*a; let v := (1-p)*b
    let X := A^2; let Y := B^2; let U := P*A; let V := (1-P)*B
    have e0 : u+v=U+V := e
    have e1 : u*x+v*y=U*X+V*Y := by dsimp [u,x,v,y,U,X,V,Y]; linear_combination 3*e-2*f
    have e2 : u*x^2+v*y^2=U*X^2+V*Y^2 := by
      dsimp [u,x,v,y,U,X,V,Y] at *; linear_combination (8*g+15*e-20*f)/3
    have e3 : u*x^3+v*y^3=U*X^3+V*Y^3 := by
      dsimp [u,x,v,y,U,X,V,Y] at *; linear_combination (-16*k+35*e-35*e1+21*e2)/5
    have isolate (x y u v X Y U V : ℝ) (different : x≠y) (live : u≠0)
        (h0 : u+v=U+V) (h1 : u*x+v*y=U*X+V*Y)
        (h2 : u*x^2+v*y^2=U*X^2+V*Y^2)
        (h3 : u*x^3+v*y^3=U*X^3+V*Y^3) : x=X ∨ x=Y := by
      have eq : u*(x-y)*((x-X)*(x-Y))=0 := by
        linear_combination h3-(y+X+Y)*h2+(y*X+y*Y+X*Y)*h1-y*X*Y*h0
      have root := (mul_eq_zero.mp eq).resolve_left (mul_ne_zero live (sub_ne_zero.mpr different))
      exact (mul_eq_zero.mp root).imp sub_eq_zero.mp sub_eq_zero.mp
    have z := isolate x y u v X Y U V sep (mul_ne_zero pp.ne' na.ne) e0 e1 e2 e3
    have w := isolate y x v u Y X V U sep.symm
      (mul_ne_zero (sub_pos.mpr qp).ne' pb.ne') (by linarith only [e0])
      (by linarith only [e1]) (by linarith only [e2]) (by linarith only [e3])
    rcases z with z|z <;> rcases w with w|w
    · have eq : u=U := by
        apply mul_right_cancel₀ (sub_ne_zero.mpr sep); rw [←z,←w] at e1
        linear_combination e1-y*e0
      have aa : a=A := by dsimp only [x,X] at z; nlinarith
      have bb : b=B := by dsimp only [y,Y] at w; nlinarith
      exact ⟨mul_right_cancel₀ na.ne (by simpa [u,U,←aa] using eq),aa,bb⟩
    · exact (sep (z.trans w.symm)).elim
    · exact (sep (z.trans w.symm)).elim
    · have eq : u=V := by
        apply mul_right_cancel₀ (sub_ne_zero.mpr sep); rw [←z,←w] at e1
        linear_combination e1-y*e0
      have neg : u<0 := mul_neg_of_pos_of_neg pp na
      have pos : 0<V := mul_pos (sub_pos.mpr qP) pB
      linarith only [eq,neg,pos]
  · rintro ⟨rfl,rfl,rfl⟩; rfl

end MathlibExt.Probability.FourOddMajorityMixtureReads
