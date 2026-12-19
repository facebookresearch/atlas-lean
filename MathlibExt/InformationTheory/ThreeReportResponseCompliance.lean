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

/-- **Three repeats identify forced-answer rates and truthful response classes.**
Conditionally independent survey bits have conditional success chance $0,1/4,3/4$ or $1$.
These are two forced-answer classes and two classes following a randomized response rule.
The count in three repeats identifies their four proportions without individual labels.
The single-success and double-success bins give the two compliant proportions directly;
subtract their predicted contributions in the endpoint bins to recover the forced classes.
The resulting four numbers are nonnegative exactly when the histogram is feasible.
With only two repeats there is a one-parameter ambiguity, including between populations
whose compliant positive-answer fractions are different.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.7, p. 662 (observations of Bernoulli trials).
Proved here: the three-count inverse and the full two-count ambiguity direction.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem three_report_response_compliance :
    let count3 := fun (a b c d : ℝ) =>
      (a+(3/4)^3*b+(1/4)^3*c,3*((1/4)*(3/4)^2*b+(3/4)*(1/4)^2*c),
        3*((1/4)^2*(3/4)*b+(3/4)^2*(1/4)*c),d+(1/4)^3*b+(3/4)^3*c)
    let count2 := fun (a b c d : ℝ) =>
      (a+(3/4)^2*b+(1/4)^2*c,2*((1/4)*(3/4)*b+(3/4)*(1/4)*c),d+(1/4)^2*b+(3/4)^2*c)
    (∀ h i j k : ℝ, let B := (8/9)*(3*i-j); let C := (8/9)*(3*j-i)
      let A := h-(27*B+C)/64; let D := k-(B+27*C)/64
      (∀ a b c d : ℝ,count3 a b c d=(h,i,j,k) ↔ a=A ∧ b=B ∧ c=C ∧ d=D) ∧
      ((∃ a b c d : ℝ,0≤a ∧ 0≤b ∧ 0≤c ∧ 0≤d ∧ a+b+c+d=1 ∧ count3 a b c d=(h,i,j,k)) ↔
        0≤A ∧ 0≤B ∧ 0≤C ∧ 0≤D ∧ h+i+j+k=1)) ∧
    (∀ a b c d x y z w : ℝ,count2 a b c d=count2 x y z w ↔
      ∃ t : ℝ,x=a-t/2 ∧ y=b+t ∧ z=c-t ∧ w=d+t/2) ∧
      count2 (1/4) (1/4) (1/4) (1/4)=count2 (1/8) (1/2) 0 (3/8) := by
  intro count3 count2; refine ⟨?_,?_,by norm_num [count2]⟩
  · intro h i j k B C A D
    have inv a b c d : count3 a b c d=(h,i,j,k) ↔ a=A ∧ b=B ∧ c=C ∧ d=D := by
      dsimp only [count3,A,D,B,C]; simp only [Prod.mk.injEq]; constructor
      · rintro ⟨e,f,g,l⟩; exact ⟨by linarith only [e,f,g],by linarith only [f,g],
          by linarith only [f,g],by linarith only [l,f,g]⟩
      · rintro ⟨rfl,rfl,rfl,rfl⟩; exact ⟨by ring,by ring,by ring,by ring⟩
    have norm : A+B+C+D=h+i+j+k := by dsimp only [A,B,C,D]; ring
    refine ⟨inv,⟨?_,?_⟩⟩
    · rintro ⟨a,b,c,d,aa,bb,cc,dd,sum,obs⟩; obtain ⟨rfl,rfl,rfl,rfl⟩ := (inv _ _ _ _).mp obs
      exact ⟨aa,bb,cc,dd,norm ▸ sum⟩
    · rintro ⟨aa,bb,cc,dd,sum⟩; exact ⟨A,B,C,D,aa,bb,cc,dd,norm.trans sum,
        (inv _ _ _ _).mpr ⟨rfl,rfl,rfl,rfl⟩⟩
  · intro a b c d x y z w; dsimp only [count2]; simp only [Prod.mk.injEq]; constructor
    · rintro ⟨h,i,j⟩; exact ⟨y-b,by linarith only [h,i],by ring,by linarith only [i],
        by linarith only [i,j]⟩
    · rintro ⟨t,rfl,rfl,rfl,rfl⟩; exact ⟨by ring,by ring,by ring⟩

end InformationTheory
