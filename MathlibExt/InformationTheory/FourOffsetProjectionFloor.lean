/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory

/-- **Four square-root variance readings lose their common floor only at a symmetric design.**
A probe at loading $t$ reports $g+\sqrt{A+2Bt+Ct^2}$, with $C>0$ and $AC>B^2$.
This includes an instrument reporting a shifted mean absolute projection of a centered
Gaussian pair, after a common rescaling. At loadings $-3,-1,1,3$, distinct fits must both
have zero cross coefficient $B$. In that case equality of the reading at one and of the
increment from one to three is necessary and sufficient. Otherwise all four parameters,
including the additive floor $g$, are determined separately.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.16, p. 667, poses estimation of a Gaussian covariance matrix.
Proved here: the four-loading criterion with an unknown additive floor on the root readout.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem four_offset_projection_floor (a b c g A B C G : ℝ) (cp : 0 < c)
    (ac : b ^ 2 < a * c) (Cp : 0 < C) (AC : B ^ 2 < A * C) :
    let Q := fun (u v w t : ℝ) => u+2*v*t+w*t^2
    let R := fun u v w f t : ℝ => f+Real.sqrt (Q u v w t)
    let F := fun u v w f : ℝ => (R u v w f (-3),R u v w f (-1),R u v w f 1,R u v w f 3)
    F a b c g=F A B C G ↔ (a=A ∧ b=B ∧ c=C ∧ g=G) ∨
      (b=0 ∧ B=0 ∧ R a b c g 1=R A B C G 1 ∧
        R a b c g 3-R a b c g 1=R A B C G 3-R A B C G 1) := by
  intro Q R F
  have pos u v w (wp : 0<w) (p : v^2<u*w) t : 0<Q u v w t := by
    apply (mul_pos_iff_of_pos_left wp).mp; dsimp only [Q]; nlinarith only [p,sq_nonneg (w*t+v)]
  let q := fun t => Real.sqrt (Q a b c t)
  let z := fun t => Real.sqrt (Q A B C t)
  have qs t : (q t)^2=Q a b c t := Real.sq_sqrt (pos _ _ _ cp ac t).le
  have zs t : (z t)^2=Q A B C t := Real.sq_sqrt (pos _ _ _ Cp AC t).le
  dsimp only [F]; simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨s₁,s₂,s₃,s₄⟩; let D := G-g
    have rad t (h : R a b c g t=R A B C G t) : q t=z t+D := by
      change g+q t=G+z t at h; dsimp only [D]; linarith only [h]
    have sq t (h : R a b c g t=R A B C G t) := congrArg (fun u : ℝ => u^2) (rad t h)
    by_cases d0 : D=0
    · have same t (h : R a b c g t=R A B C G t) : Q a b c t=Q A B C t := by
        rw [←qs,←zs,rad _ h,d0,add_zero]
      have h₁ := same _ s₂; have h₂ := same _ s₃; have h₃ := same _ s₄
      dsimp only [Q] at h₁ h₂ h₃; dsimp only [D] at d0
      left; refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,d0]
    let U := (a-A-D^2)/(2*D); let V := (b-B)/D; let W := (c-C)/(2*D)
    have eval t (h : R a b c g t=R A B C G t) : U+V*t+W*t^2=z t := by
      dsimp only [U,V,W]; field_simp [d0]; have f := sq t h
      have r := qs t; have s := zs t; dsimp only [Q] at r s; linarith only [f,r,s]
    have poly t (h : R a b c g t=R A B C G t) : (U+V*t+W*t^2)^2=A+2*B*t+C*t^2 := by
      rw [eval _ h]; exact zs t
    have n := poly _ s₁; have m := poly _ s₂; have u := poly _ s₃; have v := poly _ s₄
    have prod : V*W=0 := by linarith only [n,m,u,v]
    have mid : U*V=B := by linarith only [m,u,prod]
    have vz : V=0 := by
      rcases mul_eq_zero.mp prod with e|e
      · exact e
      · rw [e] at m u v; have c0 : V^2=C := by linarith only [m,u,v]
        have a0 : U^2=A := by linarith only [m,u,v]
        rw [←mid,←c0,←a0] at AC; nlinarith only [AC]
    right; have bz : B=0 := by rw [←mid,vz,mul_zero]
    have b0 : b=0 := by have e := (div_eq_zero_iff.mp vz).resolve_right d0; linarith only [e,bz]
    exact ⟨b0,bz,s₃,by rw [s₃,s₄]⟩
  · rintro (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,h,k⟩)
    · exact ⟨rfl,rfl,rfl,rfl⟩
    · have even u w f t : R u 0 w f (-t)=R u 0 w f t := by simp [R,Q]
      have l : R a 0 c g 3=R A 0 C G 3 := by linarith only [h,k]
      exact ⟨(even _ _ _ 3).trans (l.trans (even _ _ _ 3).symm),
        (even _ _ _ 1).trans (h.trans (even _ _ _ 1).symm),h,l⟩

end InformationTheory
