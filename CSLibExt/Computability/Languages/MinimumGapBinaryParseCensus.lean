/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Ordered binary splits constrained by adjacent-leaf priorities -/

@[expose] public section
namespace GapSplit
open Finset

/-- **A split plan marks each fork by the position of its chosen gap in the local interval.**
The two subplans operate on the gaps before and after that split. A leaf has no gap.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the full ordered binary parse shape. Defined here. -/
inductive Plan where
  | leaf | fork (i : Nat) (left right : Plan)
  deriving DecidableEq

/-- **Legal roots are exactly the positions whose priority is least in the current interval.**
The gaps have natural priorities. A tie supplies several distinct choices of root position.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
binary branching. Defined here. -/
def roots (w : List Nat) := (range w.length).filter (fun i => ∀ a ∈ w,w[i]?.getD 0≤a)

/-- **An admissible plan stops on an empty interval or splits at a legal minimum.**
Removing the selected gap keeps the relative left-to-right order of all remaining gaps.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes ordered parses. Defined here. -/
def Valid (w : List Nat) : Plan → Prop
  | .leaf => w=[] | .fork i l r => i ∈ roots w ∧ Valid (w.take i) l ∧ Valid (w.drop (i+1)) r

/-- **The family enumerates admissible split plans up to an expansion budget on each path.**
This auxiliary depth budget can be taken equal to the number of gaps. Empty intervals
always contribute a leaf.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
binary parse shapes. Defined here. -/
def plans : Nat → List Nat → Finset Plan
  | 0,w => if w=[] then {.leaf} else ∅
  | k+1,w => if w=[] then {.leaf} else (roots w).biUnion (fun i =>
      ((plans k (w.take i)) ×ˢ (plans k (w.drop (i+1)))).image (fun p => .fork i p.1 p.2))

/-- **The numeric census adds the product of the two interval counts at every least gap.**
When the budget runs out, only an empty interval contributes. The full count needs no
more depth than the length of the gap list.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
child subtrees of a binary production. Defined here. -/
def ways : Nat → List Nat → Nat
  | 0,w => if w=[] then 1 else 0 | k+1,w => if w=[] then 1 else
      ∑ i ∈ roots w,ways k (w.take i)*ways k (w.drop (i+1))

/-- **The minimum-gap recurrence counts all plans, with one plan for distinct priorities.**
Equal priorities are handled by their positions; counts refer to plans, not sequences of
operations to construct a single plan. Pairwise-distinct priorities force a unique split
at every nonempty interval, including below the root.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The book describes
full binary parse shapes. Proved here. -/
theorem census (w : List Nat) (n : Nat) (room : w.length ≤ n) :
    (∀ p,p ∈ plans n w ↔ Valid w p) ∧ (plans n w).card=ways n w ∧
    (w.Nodup → ways n w=1) := by
  have bounds (x : List Nat) (i : Nat) (h : i ∈ roots x) : i<x.length :=
    (mem_range.mp (mem_filter.mp h).1)
  have single (x : List Nat) (nd : x.Nodup) (ne : x≠[]) : ∃ i,roots x={i} := by
    have non : x.toFinset.Nonempty := by simpa using ne
    let a := x.toFinset.min' non; have mem : a ∈ x := List.mem_toFinset.mp (min'_mem _ non)
    obtain ⟨i,lt,atI⟩ := List.mem_iff_getElem.mp mem
    have small : ∀ b ∈ x,a≤b := fun b h => min'_le _ _ (List.mem_toFinset.mpr h)
    refine ⟨i,?_⟩; ext j; constructor
    · intro h; have lj := bounds _ _ h; have v := (mem_filter.mp h).2 a mem
      have v' : x[j]≤a := by simpa only [List.getElem?_eq_getElem lj,Option.getD_some] using v
      have e : x[j]=x[i] := by rw [atI]; exact Nat.le_antisymm v' (small _ (List.getElem_mem ..))
      exact mem_singleton.mpr (nd.getElem_inj_iff.mp e)
    · intro h; obtain rfl := mem_singleton.mp h; simpa [roots,lt,atI] using small
  induction n generalizing w with
  | zero => have e : w=[] := List.length_eq_zero_iff.mp (by omega); subst w
            refine ⟨?_,by simp [plans,ways]⟩; intro p; cases p <;> simp [plans,Valid,roots]
  | succ k ih =>
    by_cases empty : w=[]
    · subst w; refine ⟨?_,by simp [plans,ways]⟩; intro p; cases p <;> simp [plans,Valid,roots]
    · let L (i : Nat) := plans k (w.take i); let R (i : Nat) := plans k (w.drop (i+1))
      let J (i : Nat) := (L i ×ˢ R i).image (fun p => Plan.fork i p.1 p.2)
      have pair (i) (m : i ∈ roots w) : (w.take i).length≤k ∧ (w.drop (i+1)).length≤k := by
        have lt := bounds _ _ m; simp; omega
      have eq : plans (k+1) w=(roots w).biUnion J := by simp [plans,empty,J,L,R]
      have card (i) : (J i).card=(L i).card*(R i).card := by
        unfold J; rw [card_image_of_injective,card_product]; rintro ⟨_,_⟩ ⟨_,_⟩ h; simpa using h
      constructor
      · intro p; rw [eq]; cases p with
        | leaf => simp [J,Valid,empty]
        | fork i l r => simp [J,Valid,L,R]; grind
      · constructor
        · rw [eq,card_biUnion (by intro i _ j _ ne; apply disjoint_left.mpr; simp [J]; grind)]
          simp only [ways,ite_eq_right empty]; apply sum_congr rfl; intro i m
          rw [card,(ih _ (pair i m).1).2.1,(ih _ (pair i m).2).2.1]
        · intro nd; obtain ⟨i,one⟩ := single w nd empty; have m : i ∈ roots w := by simp [one]
          simp [ways,empty,one,(ih _ (pair i m).1).2.2 (nd.sublist (List.take_sublist ..)),
            (ih _ (pair i m).2).2.2 (nd.sublist (List.drop_sublist ..))]

end GapSplit
