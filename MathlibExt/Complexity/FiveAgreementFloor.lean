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
open Finset Real Set
open scoped BigOperators

/-- **Five copy-reader agreements recover the redraw floor and the sixth agreement.**
Four readers independently keep the same hidden label or redraw from its law on a finite label
set. Only
agreement indicators are recorded. In reader order $a,b,c,d$, omit the $b,c$ pair.
Suppose $a\ne d$ and $b\ne c$, all retentions are positive, and independent redraws
can disagree. The other five rates determine the independent-draw collision probability,
each reader's retention and the omitted agreement, without reading the label histogram.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.33, p. 240, relates noise stability for categorical outputs
to agreement. Blind calibration of copy-or-redraw readers from five pairwise agreement
frequencies is proved here. -/
theorem five_agreement_floor {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (mass : ∑ i, p i = 1) (var : (∑ i, (p i) ^ 2) < 1) (a b c d : ℝ)
    (pa : 0 < a) (pb : 0 < b) (pd : 0 < d) (ad : a ≠ d) (bc : b ≠ c) :
    let K := fun r (i j : I) => (if i=j then r else 0)+(1-r)*p j
    let W := fun r s : ℝ => ∑ i,p i*(∑ j,K r i j*K s i j)
    let u := W a b; let v := W c d; let w := W a c; let x := W b d; let y := W a d
    let z := (u*v-w*x)/(u+v-w-x); let A := sqrt ((u-z)*(y-z)/((1-z)*(x-z)))
    let B := (u-z)/((1-z)*A); let C := (w-z)/((1-z)*A); let D := (y-z)/((1-z)*A)
    u+v-w-x≠0 ∧ z=∑ i,(p i)^2 ∧ A=a ∧ B=b ∧ C=c ∧ D=d ∧ z+(1-z)*B*C=W b c := by
  classical
  intro K W u v w x y z A B C D; let f := ∑ i,(p i)^2; have pf : 0<1-f := sub_pos.mpr var
  have form r s : W r s=f+(1-f)*r*s := by
    have row i : (∑ j,K r i j*K s i j)=r*s+(r*(1-s)+s*(1-r))*p i+(1-r)*(1-s)*f := by
      have point j : K r i j*K s i j=(if j=i then r*s+(r*(1-s)+s*(1-r))*p i else 0)+
          (1-r)*(1-s)*(p j)^2 := by
        by_cases h : j=i; · subst j; simp [K]; ring
        simp [K,h,Ne.symm h]; ring
      simp_rw [point]; rw [sum_add_distrib,←mul_sum]; simp [f]
    dsimp only [W]; simp_rw [row,mul_add]
    rw [sum_add_distrib,sum_add_distrib,←sum_mul,←sum_mul,mass]
    have eq i : p i*((r*(1-s)+s*(1-r))*p i)=(r*(1-s)+s*(1-r))*(p i)^2 := by ring
    simp_rw [eq]; rw [←mul_sum]; dsimp only [f]; ring
  have den : u+v-w-x=(1-f)*(a-d)*(b-c) := by dsimp only [u,v,w,x]; simp_rw [form]; ring
  have nz : u+v-w-x≠0 :=
    den ▸ mul_ne_zero (mul_ne_zero pf.ne' (sub_ne_zero.mpr ad)) (sub_ne_zero.mpr bc)
  have fz : z=f := by apply (div_eq_iff nz).mpr; dsimp only [u,v,w,x]; simp_rw [form]; ring
  have aa : A=a := by
    have h : (u-z)*(y-z)/((1-z)*(x-z))=a^2 := by
      rw [fz]; dsimp only [u,y,x]; simp_rw [form]; simp only [add_sub_cancel_left]
      field_simp [pf.ne',pb.ne',pd.ne']
    dsimp only [A]; rw [h,sqrt_sq pa.le]
  have r t : (W a t-z)/((1-z)*A)=t := by rw [aa,fz,form]; field_simp [pf.ne',pa.ne']; ring
  exact ⟨nz,fz,aa,r b,r c,r d,by
    change z+(1-z)*((W a b-z)/((1-z)*A))*((W a c-z)/((1-z)*A))=_
    rw [r,r,fz,form]⟩

end MathlibExt.Probability
