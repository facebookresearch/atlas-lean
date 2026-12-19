/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset Set

/-- **A single hidden long gap in four geometric readings has only one reversed-position alias.**
At four ordered inspections, the underlying one-tick increments form a geometric sequence
with positive factor $r$ and arbitrary nonzero amplitude; an unknown constant offset in the
readings is immaterial. Of the three successive gaps exactly one lasts a known integer
$k\ge2$ ticks; the other two last one tick. Record the two ratios of successive observed
increments. With $F(z)=z+\cdots+z^k$, a long first gap gives $(1/F(1/r),r)$, a long
middle one $(F(r),1/F(1/r))$ and a long last one $(r,F(r))$, by adding the tick increments.
Only the first and last gap models can agree. Their exceptional factors are reciprocal:
the last-gap factor is the unique $0<u<1$ solving $uF(u)=1$, and the first-gap factor
is $1/u$. Thus restricting to decay alone removes the ambiguity without knowing the gain.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Example 1.2, p. 10, gives a law with geometrically decreasing masses.
Proved here: the complete long-gap ambiguity for positive factors, including growing signals.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem single_gap_geometric_reversal (k : ℕ) (hk : 2 ≤ k) :
    let U := fun x : ℝ => ∑ i∈range k,x^i
    let F := fun x : ℝ => x*U x
    let A := fun r : ℝ => (1/F (1/r),r)
    let B := fun r : ℝ => (F r,1/F (1/r))
    let C := fun r : ℝ => (r,F r)
    ∃ u∈Ioo (0:ℝ) 1,(∀ v>0,v*F v=1 ↔ v=u) ∧
      ∀ r>0,∀ s>0,(A r=C s ↔ r=1/u ∧ s=u) ∧ A r≠B s ∧ C r≠B s ∧ (B r=B s ↔ r=s) := by
  intro U F A B C
  have monoU : StrictMonoOn U (Ici 0) := by
    intro x hx y hy lt; apply sum_lt_sum
    · intro i _; exact pow_le_pow_left₀ hx lt.le _
    · exact ⟨1,mem_range.mpr (by omega),by simpa only [pow_one] using lt⟩
  have zer : U 0=1 := by dsimp only [U]; simp [show k≠0 by omega]
  have gt x (xp : 0<x) : 1<U x := zer ▸ monoU (show 0∈Ici (0:ℝ) from le_rfl) xp.le xp
  have lift x (xp : 0<x) : x<F x := by
    dsimp only [F]; nlinarith only [mul_pos xp (sub_pos.mpr (gt x xp))]
  have monoF : StrictMonoOn F (Ioi 0) := by
    intro x hx y hy xy; dsimp only [F]; calc
      x*U x < y*U x := mul_lt_mul_of_pos_right xy (zero_lt_one.trans (gt x hx))
      _ ≤ y*U y := mul_le_mul_of_nonneg_left (monoU hx.le hy.le xy).le hy.le
  have monoP : StrictMonoOn (fun x => x*F x) (Ioi 0) := by
    intro x hx y hy xy; calc
      x*F x < y*F x := mul_lt_mul_of_pos_right xy (hx.trans (lift x hx))
      _ ≤ y*F y := mul_le_mul_of_nonneg_left (monoF hx hy xy).le hy.le
  have cont : Continuous (fun x : ℝ => x*F x) := by dsimp only [F,U]; fun_prop
  obtain ⟨u,hu,one⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) cont.continuousOn
    (show 1∈Icc (0*F 0) (1*F 1) by
      constructor
      · norm_num
      · simpa only [one_mul] using (lift 1 (by norm_num)).le)
  change u*F u=1 at one
  have up : 0<u := hu.1.lt_of_ne (fun e => by rw [←e] at one; norm_num at one)
  have uu : u<1 := hu.2.lt_of_ne (fun e => by
    rw [e,one_mul] at one; linarith [lift 1 (by norm_num)])
  have pin v (vp : 0<v) : v*F v=1 ↔ v=u := by
    constructor
    · intro e; exact monoP.injOn vp up (e.trans one.symm)
    · rintro rfl; exact one
  have inv x (xp : 0<x) : 1/F (1/x)<x := by
    have ip := one_div_pos.mpr xp; have lf := lift _ ip
    apply (div_lt_iff₀ (ip.trans lf)).mpr; nlinarith only [mul_lt_mul_of_pos_right lf xp,
      one_div_mul_cancel xp.ne']
  refine ⟨u,⟨up,uu⟩,pin,?_⟩; intro r rp s sp
  have ip := one_div_pos.mpr rp
  constructor
  · constructor
    · intro e; have l : 1/F (1/r)=s := congrArg Prod.fst e
      have h : r=F s := congrArg Prod.snd e
      have mul := (div_eq_iff (ip.trans (lift _ ip)).ne').mp l
      have it : (1/r)*r=1 := one_div_mul_cancel rp.ne'
      have common : U (1/r)=U s := by
        apply mul_left_cancel₀ (mul_pos sp ip).ne'
        change 1=s*((1/r)*U (1/r)) at mul; change r=s*U s at h
        linear_combination -mul - it + (1/r)*h
      have srev : s=1/r := (monoU.injOn ip.le sp.le common).symm
      have atRoot : s*F s=1 := by rw [←h,srev]; exact it
      have su := (pin s sp).mp atRoot; refine ⟨?_,su⟩; rw [←su,srev]; simp
    · rintro ⟨er,es⟩; rw [er,es]
      have ei : F u=1/u := (eq_div_iff up.ne').mpr (by linarith only [one,mul_comm u (F u)])
      dsimp only [A,C]; rw [one_div_one_div,ei,one_div_one_div]
  constructor
  · intro e; have x : 1/F (1/r)=F s := congrArg Prod.fst e
    have y : r=1/F (1/s) := congrArg Prod.snd e; linarith only [x,y,inv r rp,inv s sp,lift s sp]
  constructor
  · intro e; have x : r=F s := congrArg Prod.fst e
    have y : F r=1/F (1/s) := congrArg Prod.snd e; linarith only [x,y,inv s sp,lift r rp,lift s sp]
  · constructor
    · intro e; exact monoF.injOn rp sp (congrArg Prod.fst e)
    · rintro rfl; rfl

end InformationTheory
