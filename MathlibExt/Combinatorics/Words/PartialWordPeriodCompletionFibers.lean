/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Period-block completions of a partially observed finite word -/

@[expose] public section
namespace PeriodFill
open Finset

/-- **A completed word respects the observed letters and is constant on position residues.**
Positions are zero-based. Unknown entries impose no constraint, and the last copy of the
block can be incomplete. Two completions are distinguished by their complete words.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 7, repeated words, p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
word repetition. Defined here. -/
def Fits {A : Type*} {n : Nat} (w : Fin n → Option A) (p : Nat) (x : Fin n → A) :=
  (∀ i a, w i = some a → x i = a) ∧ ∀ i j : Fin n,i.val%p=j.val%p → x i=x j

/-- **A residue is pinned when at least one observed position lies in that class.**
The stored value is not needed for counting the unpinned classes.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 7, repeated words, p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
repetition of a finite block. Defined here. -/
def pinned {A : Type*} {n : Nat} (w : Fin n → Option A) (p : Nat) :=
  (univ : Finset (Fin p)).filter (fun r => ∃ i : Fin n,i.val%p=r.val ∧ (w i).isSome)

/-- **Consistent residue observations leave one free letter choice per unpinned class.**
For a positive period at most the word length, each unpinned residue independently chooses
one alphabet letter. A completely empty alphabet contributes zero to any positive number
of free choices, with the usual zeroth-power convention. The period need not divide the
length. Whole copies of the block occur when it does divide the length.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 7, repeated words, p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
repeated words. Proved here. -/
theorem count {A : Type*} [Fintype A] [DecidableEq A] {n : Nat} (w : Fin n → Option A)
    (p : Nat) (pp : 0 < p) (bound : p ≤ n) :
    let ok := ∀ i j : Fin n,i.val%p=j.val%p → ∀ a b,w i=some a → w j=some b → a=b
    Nat.card {x : Fin n → A // Fits w p x}=
      if ok then (Fintype.card A)^(p-(pinned w p).card) else 0 := by
  classical
  intro ok; split_ifs with yes
  · let res (i : Fin n) : Fin p := ⟨i.val%p,Nat.mod_lt _ pp⟩
    let rep (r : Fin p) : Fin n := ⟨r.val,by omega⟩
    have idr (r : Fin p) : res (rep r)=r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
    let P := pinned w p; let U := Pᶜ
    have pick (r : Fin p) (m : r ∈ P) : ∃ a,∃ i,res i=r ∧ w i=some a := by
      obtain ⟨i,e,h⟩ := (mem_filter.mp m).2; obtain ⟨a,wa⟩ := Option.isSome_iff_exists.mp h
      exact ⟨a,i,Fin.ext e,wa⟩
    let val (r : Fin p) (h : r ∈ P) := (pick r h).choose
    let fill (g : U → A) (i : Fin n) :=
      if h : res i ∈ P then val (res i) h else g ⟨res i,mem_compl.mpr h⟩
    have valid (g : U → A) : Fits w p (fill g) := by
      constructor
      · intro i a e; have m : res i ∈ P := mem_filter.mpr ⟨mem_univ _,i,rfl,by simp [e]⟩
        have ⟨j,hj,vj⟩ := (pick _ m).choose_spec; simp only [fill,dite_eq_left m]
        exact yes j i (congrArg Fin.val hj) _ a vj e
      · intro i j eq; have same : res i=res j := Fin.ext eq; simp only [fill,same]
    let iso : {x : Fin n → A // Fits w p x} ≃ (U → A) := {
      toFun := fun x r => x.val (rep r.val)
      invFun := fun g => ⟨fill g,valid g⟩
      left_inv := by
        intro x; apply Subtype.ext; funext i; by_cases m : res i ∈ P
        · simp only [fill,dite_eq_left m]; obtain ⟨j,hj,atJ⟩ := (pick _ m).choose_spec
          exact ((x.property.1 j _ atJ).symm.trans (x.property.2 j i (congrArg Fin.val hj)))
        · simp only [fill,dite_eq_right m]; exact x.property.2 _ _ (congrArg Fin.val (idr (res i)))
      right_inv := by intro g; funext r; have miss := mem_compl.mp r.property
                      simp [fill,idr,miss] }
    rw [Nat.card_congr iso,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_coe,card_compl,
      Fintype.card_fin]
  · have : IsEmpty {x : Fin n → A // Fits w p x} := ⟨fun x => yes (by
      intro i j eq a b ea eb
      exact (x.property.1 i a ea).symm.trans ((x.property.2 i j eq).trans (x.property.1 j b eb)))⟩
    exact Nat.card_of_isEmpty

/-- **The completion set enumerates full words agreeing with every observation at a given period.**
Membership concerns a whole completed word, not an independently chosen representation
of its repeating block.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 7, repeated words, p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
word repetition. Defined here. -/
def completions {A : Type*} [Fintype A] [DecidableEq A] {n : Nat} (w : Fin n → Option A)
    (k : Nat) : Finset (Fin n → A) := by
  letI : DecidablePred (Fits w k) := fun x => by unfold Fits; infer_instance
  exact univ.filter (Fits w k)

/-- **For nested block lengths the count admitting only the larger constraint is a difference.**
When the smaller block length divides the larger, every completion with the smaller
period also admits the larger one. The difference excludes all completions with the
specified smaller period, not all those with some other shorter period.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 7, repeated words, p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
word powers. Proved here. -/
theorem gap {A : Type*} [Fintype A] [DecidableEq A] {n : Nat} (w : Fin n → Option A)
    (p q : Nat) (div : p ∣ q) :
    let C := completions w
    (C p ⊆ C q) ∧ (C q \ C p).card=(C q).card-(C p).card := by
  classical
  intro C; have memC (k : Nat) (x : Fin n → A) : x ∈ C k ↔ Fits w k x := by
    simp only [C,completions,mem_filter,mem_univ,true_and]
  have sub : C p ⊆ C q := by
    intro x m; obtain ⟨agree,period⟩ := (memC _ _).1 m
    refine (memC _ _).2 ⟨agree,?_⟩; intro i j eq
    apply period; simpa only [Nat.mod_mod_of_dvd _ div] using congrArg (·%p) eq
  exact ⟨sub,card_sdiff_of_subset sub⟩

end PeriodFill
