/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

/-- **Even circles of length two modulo four lose parity coverage against short burst faults.**
Color positions by bits. Probe exactly the edges whose endpoints have different colors.
A burst flipping $j$ consecutive edges is detected when its two end colors differ. Let
$D_j$ count detecting starts. For any circle of length $4k+2$, $k\ge1$, with $N$ starts,
put $E=4N-3D_1-2D_2-D_3$. It is nonnegative, and $D_2\le 2kE$, so the smallest of the
three detection rates for lengths one, two and three is at most $8k/(12k+1)$, strictly
below two thirds. The same inequalities hold on a finite collection with a permutation
of starts whose $(4k+2)$th power is the identity, so finite lotteries are included by
taking disjoint copies. The count inequalities also allow an empty set of starts and
$k=0$. The regression attains the defect inequality with positive length-two coverage
and compares with a length-eight lottery that attains two thirds.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, expresses sign noise stability using Fourier
levels. The three-length obstruction for cyclic boundary probes is derived here. -/
theorem short_burst_parity_defect {I : Type*} [Fintype I] (e : Equiv.Perm I) (f : I → Bool)
    (k : ℕ) (period : e ^ (4 * k + 2) = 1) :
    let diff := fun a b : Bool => if a=b then (0:ℕ) else 1
    let s := fun i (j : ℕ) => f ((e^j) i)
    let D := fun j => ∑ i,diff (f i) (s i j)
    let N := Fintype.card I; let E := 4*N-(3*D 1+2*D 2+D 3)
    3*D 1+2*D 2+D 3≤4*N ∧ D 2≤2*k*E ∧
      (12*k+1)*min (D 1) (min (D 2) (D 3))≤8*k*N := by
  intro diff s D N E
  have start i : s i 0=f i := by simp [s]
  have move i j t : s i (j+t)=s ((e^j) i) t := by dsimp only [s]; rw [add_comm j t,pow_add]; rfl
  have shift j t : (∑ i,diff (s i j) (s i (j+t)))=D t := by
    simp_rw [move _ j t]; exact Equiv.sum_comp (e^j) (fun i => diff (f i) (s i t))
  let cut := fun a b c d => diff a b+diff a c+diff a d+diff b c+diff b d+diff c d
  let defect := fun a b c d => 4-cut a b c d
  have count (a b c d : Bool) : cut a b c d+defect a b c d=4 := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have seam (a b c d w : Bool) : diff a w≤defect a b c d+defect b c d w := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases w <;> decide
  let F := fun i => defect (s i 0) (s i 1) (s i 2) (s i 3)
  let debt := ∑ i,F i
  have eq : 3*D 1+2*D 2+D 3+debt=4*N := by
    have z := Finset.sum_congr (s₁:=(univ:Finset I)) rfl
      (fun i _ => count (s i 0) (s i 1) (s i 2) (s i 3))
    dsimp only [cut] at z; simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at z
    have ab := shift 0 1; have ac := shift 0 2; have ad := shift 0 3
    have bc := shift 1 1; have bd := shift 1 2; have cd := shift 2 1
    change (∑ i,diff (s i 1) (s i 2))=D 1 at bc; change (∑ i,diff (s i 1) (s i 3))=D 2 at bd
    change (∑ i,diff (s i 2) (s i 3))=D 1 at cd
    simp only [Nat.zero_add] at ab ac ad
    simp only [Nat.cast_id] at z
    dsimp only [debt,F,N]; omega
  have step : D 4≤debt+debt := by
    calc D 4 ≤ ∑ i,(F i+F (e i)) := by
           apply sum_le_sum; intro i _; have h := seam (s i 0) (s i 1) (s i 2) (s i 3) (s i 4)
           dsimp only [F]; rw [←start i]; convert h using 2; simp [s,pow_succ]
         _ = _ := by rw [sum_add_distrib,Equiv.sum_comp e F]
  have subadd j t : D (j+t)≤D j+D t := by
    rw [←shift j t,←sum_add_distrib]; apply sum_le_sum; intro i _
    change diff (f i) (s i (j+t))≤diff (f i) (s i j)+diff (s i j) (s i (j+t))
    cases f i <;> cases s i j <;> cases s i (j+t) <;> decide
  have far n : D (4*n)≤n*D 4 := by
    induction n with
    | zero => simp [D,start,diff]
    | succ n ih =>
      rw [show 4*(n+1)=4*n+4 by omega,Nat.succ_mul n]
      exact (subadd _ _).trans (Nat.add_le_add_right ih _)
  have same : D (4*k)=D 2 := by
    rw [←shift 2 (4*k)]; apply sum_congr rfl; intro i _
    have back : s i (2+4*k)=f i := by dsimp only [s]; rw [add_comm,period]; rfl
    rw [back]; by_cases h : s i 2=f i; · rw [h]
    simp [diff,h,Ne.symm h]
  have strong := (same ▸ far k).trans (Nat.mul_le_mul_left k step)
  have ed : E=debt := by dsimp only [E]; omega
  have extra : D 2≤2*k*E := by rw [ed]; nlinarith only [strong]
  refine ⟨by omega,extra,?_⟩
  let d := min (D 1) (min (D 2) (D 3))
  have a : d≤D 1 := min_le_left _ _; have b : d≤D 2 := (min_le_right _ _).trans (min_le_left _ _)
  have c : d≤D 3 := (min_le_right _ _).trans (min_le_right _ _)
  have all : 6*d+debt≤4*N := by omega
  have z := Nat.mul_le_mul_left (2*k) all; change (12*k+1)*d≤8*k*N
  rw [ed] at extra; nlinarith only [z,extra,b]

end MathlibExt.Probability
