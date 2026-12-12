/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/-! # Least-period counts with nonuniform letter menus -/

@[expose] public section
namespace MaskedPeriod
open Finset Function

/-- **Turning a labeled layout reads each site from its successor in the position permutation.**
A single cyclic shift is the word case; several position cycles may share the clock.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed word positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source provides
indexed words. The position action is local. Defined here. -/
def turn {I A : Type*} (s : Equiv.Perm I) (w : I → A) : I → A := fun i => w (s i)

/-- **The classes of a clock step identify each position with its image after that many turns.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed word positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
indexed positions. The clock equivalence is local. Defined here. -/
def classes {I : Type*} (s : Equiv.Perm I) (d : Nat) : Setoid I :=
  Relation.EqvGen.setoid (fun i j => (s^d) i=j)

open scoped Classical in
/-- **Orbit menu intersections and divisor subtraction count words by their least period.**
An allowed word must meet its position menus before the clock starts. Fixed words at
a given clock are constant on its position classes. Each class contributes exactly
the size of the intersection of all its menus; an empty intersection gives no words.
For a positive clock subtract the exact populations at its proper divisors from this
product. The menus themselves need not be preserved by a turn.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed word positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
finite words, not a rotation-invariant mask. The spectrum is local. Proved here. -/
theorem census {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A] (s : Equiv.Perm I)
    (menu : I → Finset A) (d : Nat) (pos : 0 < d) :
    let W := Fintype.piFinset menu; let T := (turn s : (I → A) → I → A)
    let Q := Quotient (classes s d); let tag := Quotient.mk (classes s d)
    let opts := fun c : Q => univ.filter (fun a => ∀ i,tag i=c → a ∈ menu i)
    let exactCount := fun e => (W.filter (fun w => minimalPeriod T w=e)).card
    let allCount := ∏ c : Q,(opts c).card
    (W.filter (IsPeriodicPt T d)).card=allCount ∧
      exactCount d=allCount-∑ e ∈ d.properDivisors,exactCount e := by
  classical
  intro W T Q tag opts exactCount allCount
  have turns (e) (w : I → A) (i) : T^[e] w i=w ((s^e) i) := by
    induction e generalizing i w with
    | zero => simp [T]
    | succ e ih => rw [Function.iterate_succ_apply',pow_succ]; exact ih _ _
  have appears (w : I → A) : IsPeriodicPt T d w ↔ ∀ i,w ((s^d) i)=w i := by
    constructor
    · intro h i; exact (turns d w i).symm.trans (congrFun h i)
    · intro h; exact funext (fun i => (turns d w i).trans (h i))
  have factor (w : I → A) (h : IsPeriodicPt T d w) : ∃ v : Q → A,∀ i,v (tag i)=w i := by
    refine ⟨Quotient.lift w ?_,fun _ => rfl⟩; intro a b rel
    change Relation.EqvGen (fun i j => (s^d) i=j) a b at rel
    induction rel with
    | rel i j e => subst j; exact ((appears w).1 h i).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  have fixed : (W.filter (IsPeriodicPt T d)).card=allCount := by
    change _=∏ c : Q,(opts c).card; rw [←Fintype.card_piFinset]; symm
    apply card_bij (fun v _ i => v (tag i))
    · intro v vm; have choices := Fintype.mem_piFinset.mp vm; apply mem_filter.mpr
      refine ⟨Fintype.mem_piFinset.mpr (fun i => (mem_filter.mp (choices (tag i))).2 i rfl),?_⟩
      apply (appears _).2; intro i; apply congrArg v; symm; apply Quotient.sound
      exact Relation.EqvGen.rel (r:=fun i j => (s^d) i=j) i _ rfl
    · intro v _ u _ e; funext c; induction c using Quotient.inductionOn with
      | _ i => exact congrFun e i
    · intro w wm; obtain ⟨m,h⟩ := mem_filter.mp wm; obtain ⟨v,eq⟩ := factor w h
      refine ⟨v,Fintype.mem_piFinset.mpr ?_,funext eq⟩; intro c; apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩; rintro i rfl; rw [eq]; exact Fintype.mem_piFinset.mp m i
  refine ⟨fixed,?_⟩
  let B := W.filter (IsPeriodicPt T d)
  have parts := card_eq_sum_card_fiberwise (s:=B) (t:=d.divisors) (f:=minimalPeriod T)
    (fun w m => Nat.mem_divisors.mpr ⟨(mem_filter.mp m).2.minimalPeriod_dvd,pos.ne'⟩)
  have fiber (e) (em : e ∈ d.divisors) :
      (B.filter (fun w => minimalPeriod T w=e)).card=exactCount e := by
    apply congrArg Finset.card; ext w
    simp only [B,mem_filter,isPeriodicPt_iff_minimalPeriod_dvd]
    have divides := (Nat.mem_divisors.mp em).1; aesop
  have add : B.card=exactCount d+∑ e ∈ d.properDivisors,exactCount e := by
    rw [parts,sum_congr rfl fiber,←Nat.cons_self_properDivisors pos.ne']; simp
  change B.card=allCount at fixed; omega

end MaskedPeriod
