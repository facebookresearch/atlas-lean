/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **A robust logistic dose changes from a single setting to a reciprocal pair.**
A Bernoulli response has success odds $at$ or $t/a$ at chosen positive dose $t$, where
$a\ge1$ is known but the state is not. Information for a log-odds shift at odds $x$ is
$H(x)=x/(1+x)^2$. Maximize the smaller statewise mean information over finite lotteries
of positive doses with nonnegative weights summing to one. Set $A=a+1/a$. An equal split
between $x$ and $1/x$ attains the optimum, with $x\ge1$ and $x+1/x=\max(2,A-8/A)$.
For $A\le4$ the split collapses to the neutral dose. For $A>4$ no single dose can attain
the lottery value, even one chosen using the known separation.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.46, p. 184, considers Fisher information in a parametric family.
Proved here: the finite-separation design transition for reciprocal logistic odds states.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem reciprocal_logistic_dose_split (a : ℝ) (ha : 1 ≤ a) :
    let A := a+1/a; let H := fun z : ℝ => z/(1+z)^2
    ∃ x≥1,x+1/x=max 2 (A-8/A) ∧ (x=1 ↔ A≤4) ∧
      let M := (H (a*x)+H (x/a))/2
      min ((H (a*x)+H (a/x))/2) ((H (x/a)+H ((1/x)/a))/2)=M ∧
      (∀ (n : ℕ) (w t : Fin n → ℝ),(∀ i,0≤w i ∧ 0<t i) → ∑ i,w i=1 →
        min (∑ i,w i*H (a*t i)) (∑ i,w i*H (t i/a))≤M) ∧
      (4<A → ∀ t>0,min (H (a*t)) (H (t/a))<M) := by
  intro A H; have ap : 0<a := by linarith
  have aa : a*A=a^2+1 := by dsimp only [A]; field_simp
  have age : 2≤A := by apply le_of_mul_le_mul_left _ ap; nlinarith only [aa,sq_nonneg (a-1)]
  have Ap : 0<A := by linarith
  let z := max 2 (A-8/A); have z2 : 2≤z := le_max_left ..; have zp : 0<z := by linarith
  have phase : z=2 ↔ A≤4 := by
    dsimp only [z]; rw [max_eq_left_iff]; constructor
    · intro h; have k : A*(A-8/A)≤A*2 := mul_le_mul_of_nonneg_left h Ap.le
      field_simp [Ap.ne'] at k; by_contra! big
      nlinarith only [k,mul_pos (sub_pos.mpr big) (by linarith : 0<A+2)]
    · intro h; apply le_of_mul_le_mul_left _ Ap
      have eq : A*(A-8/A)=A^2-8 := by field_simp
      nlinarith only [eq,mul_nonneg (sub_nonneg.mpr h) (by linarith : 0≤A+2)]
  let x := (z+Real.sqrt (z^2-4))/2
  have rad : 0≤z^2-4 := by nlinarith only [z2,sq_nonneg (z-2)]
  have x1 : 1≤x := by dsimp only [x]; linarith only [z2,Real.sqrt_nonneg (z^2-4)]
  have xp : 0<x := by linarith
  have root : x+1/x=z := by
    apply (mul_right_cancel₀ xp.ne'); field_simp [xp.ne']; dsimp only [x]
    nlinarith only [Real.sq_sqrt rad]
  have one : x=1 ↔ A≤4 := by
    rw [←phase]; constructor
    · intro eq; rw [eq] at root; norm_num at root; linarith
    · intro eq; rw [eq] at root; field_simp [xp.ne'] at root; nlinarith only [root,sq_nonneg (x-1)]
  let F := fun u : ℝ => (A*u+4)/(A+u)^2
  have ident t (tp : 0<t) : H (a*t)+H (t/a)=F (t+1/t) := by
    have den : 0<a+1/a+(t+1/t) := by positivity
    dsimp only [H,F,A]; field_simp [ap.ne',tp.ne',den.ne']; ring
  have tu (t : ℝ) (tp : 0<t) : 2≤t+1/t := by
    have k : (t+1/t)*t=t^2+1 := by field_simp
    apply le_of_mul_le_mul_right _ tp; nlinarith only [k,sq_nonneg (t-1)]
  have unique u (hu : 2≤u) (ne : u≠z) : F u<F z := by
    have up : 0<u := by linarith
    have pz : 0<A+z := by positivity
    have pu : 0<A+u := by positivity
    dsimp only [F]; apply (div_lt_div_iff₀ (sq_pos_of_pos pu) (sq_pos_of_pos pz)).mpr
    have sep : 0<(A*z+4)*(u-z)^2 := mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
    have more : 0≤(u-z)*(A+z)*(A*z+8-A^2) := by
      by_cases cut : A≤4
      · rw [phase.mpr cut]; apply mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (by positivity))
        nlinarith only [mul_nonneg (sub_nonneg.mpr cut) (by linarith : 0≤A+2)]
      · have nz : z=A-8/A := by
          rcases max_cases (2:ℝ) (A-8/A) with h|h
          · exact (cut (phase.mp h.1)).elim
          · exact h.1
        have zero : A*z+8-A^2=0 := by rw [nz]; field_simp; ring
        rw [zero,mul_zero]
    nlinarith only [sep,more]
  have cap t (tp : 0<t) : H (a*t)+H (t/a)≤F z := by
    rw [ident t tp]; by_cases eq : t+1/t=z; · rw [eq]
    exact (unique _ (tu t tp) eq).le
  have vx := ident x xp; rw [root] at vx
  have flip t (tp : 0<t) : H (1/t)=H t := by dsimp only [H]; field_simp; ring
  have flip1 : H (a/x)=H (x/a) := by rw [←flip (x/a) (div_pos xp ap)]; congr 1; field_simp
  have flip2 : H ((1/x)/a)=H (a*x) := by rw [←flip (a*x) (mul_pos ap xp)]; congr 1; field_simp
  refine ⟨x,x1,root,one,?_,?_,?_⟩
  · rw [flip1,flip2,add_comm (H (x/a)),min_self]
  · intro n w t good total; rw [vx]; have each := sum_le_sum (s:=univ) fun i _ =>
        mul_le_mul_of_nonneg_left (cap (t i) (good i).2) (good i).1
    simp only [mul_add,sum_add_distrib,←sum_mul,total,one_mul] at each
    rcases le_total (∑ i,w i*H (a*t i)) (∑ i,w i*H (t i/a)) with l|l
    · rw [min_eq_left l]; linarith only [l,each]
    · rw [min_eq_right l]; linarith only [l,each]
  · intro big t tp; rw [vx]; by_contra! le
    have h1 := le.trans (min_le_left ..); have h2 := le.trans (min_le_right ..)
    have tight : H (a*t)+H (t/a)=F z := by linarith only [h1,h2,cap t tp]
    have eq : H (a*t)=H (t/a) := by linarith only [h1,h2,tight]
    have nt : t+1/t=z := by
      by_contra ne; exact (unique _ (tu t tp) ne).ne ((ident t tp).symm.trans tight)
    have an : a≠1 := by intro h; dsimp only [A] at big; rw [h] at big; norm_num at big
    have num : (a^2-1)*(t^2-1)=0 := by
      dsimp only [H] at eq; field_simp [ap.ne',tp.ne'] at eq
      linear_combination -eq
    have ca : a^2-1≠0 := by
      nlinarith only [mul_pos (sub_pos.mpr (lt_of_le_of_ne ha an.symm)) (by linarith : 0<a+1)]
    have t1 : t=1 := by nlinarith only [(mul_eq_zero.mp num).resolve_left ca,tp,sq_nonneg (t-1)]
    rw [t1] at nt; norm_num at nt; linarith only [phase.mp nt.symm,big]

end InformationTheory
