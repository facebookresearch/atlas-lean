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
# Three-bucket conditional collision twins

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan considers static bucket collisions. The
pair-conditioned and pooled observations and their geometric-progression ambiguity are derived
here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.GeometricThreeBucketCollisionTwin

/-- **Three pair-conditioned and one pooled collision probability.** Use the middle
label as the unit of mass, so the three masses are proportional to $a,1,c$. For each
named pair retain both independent draws only when both are in that pair, and report
whether their labels agree. The final reading uses all draws without conditioning.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan considers collisions among bucket addresses. This
pair-and-pool readout of three normalized loads is defined here. -/
noncomputable def profile (a c : ℝ) :=
  let pair := fun x y : ℝ ↦ (x^2+y^2)/(x+y)^2
  (pair a 1,pair 1 c,pair a c,(a^2+1+c^2)/(a+1+c)^2)

/-- **A geometric progression is the only nontrivial three-bucket collision twin.**
Assume the reference loads are strictly increasing in the three named slots and
are positive. Normalize both models by their middle loads; the competitor need not
be sorted. Matching every pair collision and the pooled collision preserves the two
outer loads, or interchanges them with their product equal to one. The second branch
therefore requires that the middle mass be the geometric mean of the outer masses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan treats static bucket collisions. This inverse under
tie-only observations of pairs and the full pool is derived here. -/
theorem twins (a c A C : ℝ) (ordered : 0 < a ∧ a < 1 ∧ 1 < c) (pos : 0 < A ∧ 0 < C) :
    profile a c=profile A C ↔ (A=a ∧ C=c) ∨ (a*c=1 ∧ A=c ∧ C=a) := by
  obtain ⟨pa,la,hc⟩ := ordered; obtain ⟨pA,pC⟩ := pos; have pc : 0<c := by linarith
  have pair (x y X Y : ℝ) (h : 0<x+y ∧ 0<X+Y)
      (obs : (x^2+y^2)/(x+y)^2=(X^2+Y^2)/(X+Y)^2) : x*Y=y*X ∨ x*X=y*Y := by
    have e := (div_eq_div_iff (pow_ne_zero 2 h.1.ne') (pow_ne_zero 2 h.2.ne')).mp obs
    have f : (x*Y-y*X)*(x*X-y*Y)=0 := by linear_combination e/2
    exact (mul_eq_zero.mp f).imp sub_eq_zero.mp sub_eq_zero.mp
  constructor
  · intro h; simp only [profile,Prod.mk.injEq] at h; obtain ⟨u,v,z,pooled⟩ := h
    have x := pair a 1 A 1 ⟨by linarith,by linarith⟩ u
    have y := pair 1 c 1 C ⟨by linarith,by linarith⟩ v
    have outer := pair a c A C ⟨by linarith,by linarith⟩ z
    simp only [mul_one,one_mul] at x y
    have na : a*a≠1 := by nlinarith only [mul_pos (sub_pos.mpr la) (show 0<1+a by linarith)]
    have nc : c*c≠1 := by nlinarith only [mul_pos (sub_pos.mpr hc) (show 0<c+1 by linarith)]
    rcases x with x|x <;> rcases y with y|y
    · exact .inl ⟨x.symm,y⟩
    · subst A; rcases outer with z|z
      · have e := mul_left_cancel₀ pa.ne' (by simpa [mul_comm] using z : a*C=a*c)
        exact .inl ⟨rfl,e⟩
      · exact (na (z.trans y.symm)).elim
    · subst C; rcases outer with z|z
      · have e := mul_right_cancel₀ pc.ne' (by simpa [mul_comm] using z : a*c=A*c)
        exact .inl ⟨e.symm,rfl⟩
      · exact (nc (z.symm.trans x)).elim
    · have aa : A=1/a := (eq_div_iff pa.ne').mpr (by linarith only [x])
      have cc : C=1/c := (eq_div_iff pc.ne').mpr (by linarith only [y])
      rw [aa,cc] at pooled; field_simp at pooled
      have root : (a^2-c)*(1-a*c)*(c^2-a)=0 := by linear_combination pooled/2
      have l : a^2-c≠0 := by nlinarith only [hc,la,mul_pos pa (sub_pos.mpr la)]
      have r : c^2-a≠0 := by nlinarith only [hc,la,mul_pos pc (sub_pos.mpr hc)]
      have e := (mul_eq_zero.mp ((mul_eq_zero.mp root).resolve_right r)).resolve_left l
      have gp : a*c=1 := by linarith
      exact .inr ⟨gp,mul_left_cancel₀ pa.ne' (x.trans gp.symm),
        mul_left_cancel₀ pc.ne' (by linarith only [y,gp] : c*C=c*a)⟩
  · rintro (⟨rfl,rfl⟩|⟨gp,rfl,rfl⟩)
    · rfl
    · simp only [profile,Prod.mk.injEq]; refine ⟨?_,?_,?_,?_⟩
      · field_simp; linear_combination 2*(C-A)*gp
      · field_simp; linear_combination -2*(C-A)*gp
      · ring
      · ring

end MathlibExt.Combinatorics.GeometricThreeBucketCollisionTwin
