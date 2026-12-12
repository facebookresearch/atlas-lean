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

/-- **A one-lag and a two-lag pair count calibrate a detector of hidden state switches.**
A stationary two-state chain has positive switch probabilities $a,b$ in its two states.
Each true switch is independently reported with probability $q>0$; non-switches are silent.
Both switch probabilities are strictly below one. Let $x$ be the marginal report rate and
$y,z$ the joint report rates for transitions one and two steps apart, respectively. Among
all such chains the feasible detector retentions form $(x,1]$ when $y=x^2$. Otherwise the
only possible retention is $2y(y-x^2)/[x(y-z)]$. No state labels or unthinned counts are
observed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.32, p. 181, asks about a two-state Markov process with erased
observations. Proved here: the feasible retention set from thinned switch reports.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem thinned_switch_lag_calibration (a b q Q : ℝ) (ai : a ∈ Set.Ioo (0 : ℝ) 1)
    (bi : b ∈ Set.Ioo (0 : ℝ) 1) (qi : q ∈ Set.Ioc (0 : ℝ) 1) :
    let T := fun a b q : ℝ =>
      let l := b/(a+b)*a; let r := a/(a+b)*b
      (q*(l+r),q^2*(l*b+r*a),q^2*(l*((1-b)*b+b*a)+r*((1-a)*a+a*b)))
    let x := (T a b q).1; let y := (T a b q).2.1; let z := (T a b q).2.2
    (∃ A∈Set.Ioo (0:ℝ) 1,∃ B∈Set.Ioo (0:ℝ) 1,Q∈Set.Ioc (0:ℝ) 1 ∧ T A B Q=T a b q) ↔
      if y=x^2 then Q∈Set.Ioc x 1 else Q=2*y*(y-x^2)/(x*(y-z)) := by
  intro T x y z
  let m := fun a b q : ℝ => 2*q*a*b/(a+b)
  let c := fun a b q : ℝ => q^2*a*b
  let g := fun a b q : ℝ => (m a b q)^2+(1-a-b)*(c a b q-(m a b q)^2)
  have form x y t (xp : 0<x) (yp : 0<y) : T x y t=(m x y t,c x y t,g x y t) := by
    dsimp only [T,m,c,g]
    have s := add_pos xp yp
    simp only [Prod.mk.injEq]
    refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring
  have defect x y t (xp : 0<x) (yp : 0<y) :
      c x y t-(m x y t)^2=t^2*x*y*(x-y)^2/(x+y)^2 := by
    dsimp only [c,m]; have n := add_pos xp yp; field_simp; ring
  have zero x y t (xp : 0<x) (yp : 0<y) (tp : 0<t) : c x y t-(m x y t)^2=0 ↔ x=y := by
    rw [defect x y t xp yp]; constructor
    · intro h; by_contra ne
      exact (div_pos (mul_pos (mul_pos (mul_pos (sq_pos_of_pos tp) xp) yp)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))) (sq_pos_of_pos (add_pos xp yp))).ne' h
    · rintro rfl; simp
  have diag x t (xp : 0<x) : T x x t=(t*x,(t*x)^2,(t*x)^2) := by
    rw [form _ _ _ xp xp]
    dsimp only [g,m,c]
    simp only [Prod.mk.injEq]
    refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring
  have calcQ a b q (ap : 0<a) (bp : 0<b) (qp : 0<q) (ne : c a b q≠(m a b q)^2) :
      q=2*c a b q*(c a b q-(m a b q)^2)/(m a b q*(c a b q-g a b q)) := by
    have p : 0<m a b q := div_pos (by positivity) (add_pos ap bp)
    have fact : c a b q-g a b q=(a+b)*(c a b q-(m a b q)^2) := by dsimp only [g]; ring
    have norm : q*(m a b q*(a+b))=2*c a b q := by dsimp only [m,c]; field_simp
    rw [fact]; apply (eq_div_iff (mul_ne_zero p.ne' (mul_ne_zero (add_pos ap bp).ne'
      (sub_ne_zero.mpr ne)))).mpr
    linear_combination (c a b q-(m a b q)^2)*norm
  simp only [x,y,z,form a b q ai.1 bi.1]
  by_cases ne : c a b q=(m a b q)^2
  · rw [ite_eq_left ne]; have same := (zero a b q ai.1 bi.1 qi.1).mp (sub_eq_zero.mpr ne); subst b
    have mm : m a a q=q*a := by dsimp only [m]; field_simp [ai.1.ne']; ring
    have target := diag a q ai.1; rw [form a a q ai.1 ai.1] at target
    rw [target,mm]; constructor
    · rintro ⟨A,ha,B,hb,hq,eq⟩; rw [form A B Q ha.1 hb.1,Prod.mk.injEq,Prod.mk.injEq] at eq
      have d : c A B Q-(m A B Q)^2=0 := by rw [eq.1,eq.2.1,sub_self]
      have e := (zero A B Q ha.1 hb.1 hq.1).mp d; subst B
      have me : m A A Q=Q*A := by dsimp only [m]; field_simp [ha.1.ne']; ring
      refine ⟨?_,hq.2⟩; rw [←eq.1,me]; simpa using mul_lt_mul_of_pos_left ha.2 hq.1
    · rintro ⟨l,u⟩; have pp := mul_pos qi.1 ai.1; have qp := pp.trans l
      have p : q*a/Q∈Set.Ioo (0:ℝ) 1 := ⟨div_pos pp qp,(div_lt_one qp).mpr l⟩
      refine ⟨_,p,_,p,⟨qp,u⟩,?_⟩; rw [diag _ _ p.1,show Q*(q*a/Q)=q*a by field_simp]
  · rw [ite_eq_right ne]; have val := calcQ a b q ai.1 bi.1 qi.1 ne
    constructor
    · rintro ⟨A,hA,B,hB,hQ,eq⟩; rw [form _ _ _ hA.1 hB.1,Prod.mk.injEq,Prod.mk.injEq] at eq
      have n : c A B Q≠(m A B Q)^2 := by rw [eq.1,eq.2.1]; exact ne
      simpa only [eq.1,eq.2.1,eq.2.2] using calcQ A B Q hA.1 hB.1 hQ.1 n
    · intro h; rw [←val] at h; subst Q; exact ⟨a,ai,b,bi,qi,form _ _ _ ai.1 bi.1⟩

end InformationTheory
