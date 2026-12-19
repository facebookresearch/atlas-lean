/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-! # Snapshot spacing and uniform replay work -/

@[expose] public section
namespace ReplaySpacing
open Finset Function

/-- **A gap serves its successive query clocks with zero through one less than its size in steps.**
The snapshot is available at its first clock. All queries have the same weight.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, configurations and steps, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes configurations evolving in discrete steps. Defined here. -/
def work (g : Nat) := (range g).sum id

/-- **Balanced gaps give one extra clock to the indicated number of initial intervals.**
Rearrangements of these gap sizes have the same work and peak replay distance.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, configurations and steps, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
clocked computation. Defined here. -/
def layout {b : Nat} (q r : Nat) (i : Fin b) := q+if i.val<r then 1 else 0

/-- **Uniform total replay work is minimized precisely by gaps of the two balanced sizes.**
There are $b>0$ nonempty gaps and $bq+r$ query times, with $q>0$ and $r<b$. The displayed
layout attains the total-work bound and also the least possible worst distance. Inside a
gap, replaying its local offset from the checkpoint gives the correct global configuration.
Snapshot creation and restoration themselves have no charge here.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, configurations and steps, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the stepwise machine model. Proved here. -/
theorem optimum {X : Type*} (step : X → X) (x : X) (b q r : Nat) (qp : 0 < q) (rb : r < b) :
    let a := layout (b:=b) q r
    (∀ start j,step^[j] (step^[start] x)=step^[start+j] x) ∧
    (∑ i,a i)=b*q+r ∧ (∑ i,work (a i))=b*work q+r*q ∧
    ∀ g : Fin b → Nat,(∀ i,0<g i) → (∑ i,g i)=b*q+r →
      (∑ i,work (a i))≤∑ i,work (g i) ∧
      ((∑ i,work (a i))=(∑ i,work (g i)) ↔ ∀ i,g i=q ∨ g i=q+1) ∧
      (∀ h,(∀ i,g i-1≤h) → ∀ i,a i-1≤h) := by
  intro a
  have small : (univ.filter (fun i : Fin b => i.val<r)).card=r := by
    let f : Fin r ↪ Fin b := ⟨fun j => ⟨j.val,by omega⟩,
      fun _ _ h => Fin.ext (congrArg (fun i : Fin b => i.val) h)⟩
    have e : univ.filter (fun i : Fin b => i.val<r)=univ.map f := by
      ext i; simp only [mem_filter,mem_univ,true_and,mem_map]
      exact ⟨fun h => ⟨⟨i.val,h⟩,rfl⟩,fun ⟨j,h⟩ => h ▸ j.isLt⟩
    simp [e]
  have sumA : (∑ i,a i)=b*q+r := by simp [a,layout,sum_add_distrib,sum_boole,small]
  have workA : (∑ i,work (a i))=b*work q+r*q := by
    have per (i : Fin b) : work (a i)=work q+(if i.val<r then q else 0) := by
      by_cases h : i.val<r <;> simp [a,layout,h,work,sum_range_succ]
    simp only [per,sum_add_distrib]; rw [←sum_filter]; simp [small]
  have tri (g : Nat) : 2*(work g:Int)=(g:Int)*((g:Int)-1) := by
    induction g with
    | zero => simp [work]
    | succ n ih => have e : work (n+1)=work n+n := sum_range_succ ..
                   rw [e]; push_cast; nlinarith
  refine ⟨fun start j => by rw [Nat.add_comm,iterate_add_apply],sumA,workA,?_⟩
  intro g positive len
  let err (i : Fin b) : Int := ((g i:Int)-q)*((g i:Int)-q-1)
  have nn (i) : 0≤err i := by dsimp [err]; by_cases h : (g i:Int)≤q
                              · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
                              · exact mul_nonneg (by omega) (by omega)
  have zero (i) : err i=0 ↔ g i=q ∨ g i=q+1 := by simp [err,mul_eq_zero]; omega
  have each (i) : 2*(work (g i):Int)=2*(work q:Int)+2*(q:Int)*((g i:Int)-q)+err i := by
    have hi := tri (g i); have hq := tri q; dsimp [err]; nlinarith
  have e : (∑ i,2*(work (g i):Int))=∑ i,(2*(work q:Int)+2*(q:Int)*((g i:Int)-q)+err i) :=
    sum_congr rfl (fun i _ => each i)
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,←Nat.cast_sum] at e
  rw [len] at e; push_cast at e
  rw [←Nat.cast_sum] at e
  have bal : 2*(↑(∑ i,work (a i)) : Int)=2*(↑(∑ i,work (g i)) : Int)-∑ i,err i := by
    rw [workA,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]; nlinarith only [e]
  have tot := sum_nonneg (fun i (_ : i ∈ (univ : Finset (Fin b))) => nn i)
  refine ⟨by omega,?_,?_⟩
  · rw [←show (∑ i,err i)=0 ↔ ∀ i,g i=q ∨ g i=q+1 by
      rw [sum_eq_zero_iff_of_nonneg (fun i _ => nn i)]; simp [zero]]; omega
  · intro h cap i; by_contra! bad
    have lim (j) : g j≤h+1 := by have := cap j; omega
    have sum := sum_le_sum (s:=(univ : Finset (Fin b))) (fun i _ => lim i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,len] at sum
    change b*q+r≤b*(h+1) at sum
    by_cases small : i.val<r
    · simp [a,layout,small] at bad; have le : h+1≤q := by omega
      have u := Nat.mul_le_mul_left b le; omega
    · simp [a,layout,small] at bad; have le : h+1<q := by omega
      have u := Nat.mul_lt_mul_of_pos_left le (by omega : 0<b); omega

end ReplaySpacing
