/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic

/-! # Realizing palindrome tables by coloring forced equality classes -/

@[expose] public section
namespace PalReport

/-- **A substring is palindromic when its outer letters agree and its interior is palindromic.**
The arguments are the start and the length of a valid half-open factor. Both a unit
factor and the empty factor are palindromes.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed factors. The recursive predicate is local. Defined here. -/
def Pal {n : Nat} {A : Type*} (w : Fin n → A) (i : Nat) : (k : Nat) → i+k ≤ n → Prop
  | 0,_ => True | 1,_ => True | k+2,h =>
    w ⟨i,by omega⟩=w ⟨i+k+1,by omega⟩ ∧ Pal w (i+1) k (by omega)

/-- **Every reported positive span links its outer positions in the endpoint equality relation.**
Only nontrivial spans produce links. Take their equivalence closure before imposing
any inequality from a negative observation.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
finite word indices. The quotient is local. Defined here. -/
def classes (n : Nat) (P : Nat → Nat → Bool) : Setoid (Fin n) :=
  Relation.EqvGen.setoid (fun a b => a < b ∧ P a.val (b.val-a.val+1)=true)

open scoped Classical in
/-- **An inverse palindrome table is a proper coloring problem on its forced position classes.**
Check the two base lengths and the positive-interior implication. Each negative span
with a positive interior then demands unequal endpoint colors. Pullback from the
quotient gives a bijection with realizing words, so the number on any finite alphabet
is exactly the proper coloring count. On the quotient itself as alphabet, a solution
exists precisely when the local checks pass and no inequality is a loop.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
indexed substrings. The realization test and count are local. Proved here. -/
theorem realization {n : Nat} (P : Nat → Nat → Bool) (A : Type) [Fintype A] :
    let Q := Quotient (classes n P); let tag := Quotient.mk (classes n P)
    let localOk := (∀ i ≤ n,P i 0=true) ∧ (∀ i < n,P i 1=true) ∧
      ∀ i k,i+(k+2) ≤ n → P i (k+2)=true → P (i+1) k=true
    let fits := fun {B : Type} (w : Fin n → B) => ∀ i k (h : i+k ≤ n),P i k=true ↔ Pal w i k h
    let edge := fun {B : Type} (c : Q → B) => ∀ i k (h : i+(k+2) ≤ n),
      P (i+1) k=true → P i (k+2)=false → c (tag ⟨i,by omega⟩)≠c (tag ⟨i+k+1,by omega⟩)
    (Nonempty {w : Fin n → Q // fits w} ↔ localOk ∧ edge id) ∧
      (localOk → Nonempty ({c : Q → A // edge c} ≃ {w : Fin n → A // fits w})) ∧
      (if localOk then Fintype.card {c : Q → A // edge c} else 0)=
        Fintype.card {w : Fin n → A // fits w} := by
  classical
  intro Q tag localOk fits edge
  have force {B : Type} {w : Fin n → B} (ok : fits w) :
      localOk ∧ ∃ c : Q → B,edge c ∧ ∀ i,c (tag i)=w i := by
    have good : localOk := by
      refine ⟨fun i hi => (ok i 0 (by omega)).2 trivial,
        fun i hi => (ok i 1 (by omega)).2 trivial,?_⟩
      intro i k h yes; exact (ok (i+1) k (by omega)).2 ((ok i (k+2) h).1 yes).2
    have const {a b : Fin n} (h : (classes n P).r a b) : w a=w b := by
      change Relation.EqvGen _ a b at h; induction h with
      | rel a b cond =>
        obtain ⟨lt,yes⟩ := cond; let k := b.val-a.val-1
        have e : b.val-a.val+1=k+2 := by dsimp [k]; omega
        rw [e] at yes; have match' := ((ok a.val (k+2) (by dsimp [k]; omega)).1 yes).1
        convert match' using 2; apply Fin.ext; dsimp [k]; omega
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ il ir => exact il.trans ir
    let c : Q → B := Quotient.lift w (fun _ _ eq => const eq)
    refine ⟨good,c,?_,fun _ => rfl⟩; intro i k h inside no agree
    have yes := (ok i (k+2) h).2 ⟨agree,(ok (i+1) k (by omega)).1 inside⟩; simp_all
  have lift {B : Type} (good : localOk) {c : Q → B} (e : edge c) : fits (c ∘ tag) := by
    intro i k bound; induction k using Nat.strong_induction_on generalizing i with | ind k ih =>
      match k with
      | 0 => simp [Pal,good.1 i (by omega)]
      | 1 => simp [Pal,good.2.1 i (by omega)]
      | k+2 =>
        have mid := ih k (by omega) (i+1) (by omega); constructor
        · intro yes; refine ⟨?_,mid.1 (good.2.2 i k bound yes)⟩
          apply congrArg c; apply Quotient.sound
          refine Relation.EqvGen.rel
            (r:=fun a b : Fin n => a < b ∧ P a.val (b.val-a.val+1)=true) _ _ ?_
          exact ⟨by change i < i+k+1; omega,by dsimp; convert yes using 2; omega⟩
        · rintro ⟨eq,interior⟩; cases y : P i (k+2) with
          | true => rfl
          | false => exact (e i k bound (mid.2 interior) y eq).elim
  have bij (good : localOk) : Nonempty ({c : Q → A // edge c} ≃ {w : Fin n → A // fits w}) := by
    let f (c : {c : Q → A // edge c}) : {w : Fin n → A // fits w} :=
      ⟨c.val ∘ tag,lift good c.property⟩
    refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
    · rintro c d h; apply Subtype.ext; funext q; induction q using Quotient.inductionOn with
      | _ i => exact congrFun (congrArg Subtype.val h) i
    · rintro ⟨w,ok⟩; obtain ⟨_,c,e,h⟩ := force ok; exact ⟨⟨c,e⟩,Subtype.ext (funext h)⟩
  refine ⟨⟨?_,fun ⟨g,e⟩ => ⟨⟨id ∘ tag,lift g e⟩⟩⟩,bij,?_⟩
  · rintro ⟨⟨w,ok⟩⟩; obtain ⟨good,c,e,_⟩ := force ok; refine ⟨good,?_⟩
    intro i k bound m y eq; exact e i k bound m y (congrArg c eq)
  · split_ifs with h
    · exact Fintype.card_congr (bij h).some
    · have : IsEmpty {w : Fin n → A // fits w} := ⟨fun w => h (force w.property).1⟩
      simp

end PalReport
