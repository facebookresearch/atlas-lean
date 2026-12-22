/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Local observability of a single forced Boolean formula output -/

@[expose] public section
namespace FormulaFault
open Finset

/-- **An ordered Boolean formula has input occurrences and arbitrary binary gates.**
Several leaves may name the same input but each occurrence has its own address. The
representation does not share internal gate outputs across different branches.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuits, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines Boolean circuit
evaluation. Defined here. -/
inductive Form (I : Type*) where
  | leaf (i : I) | gate (op : Bool → Bool → Bool) (l r : Form I)

/-- **A fault-free evaluation reads each input and applies the indicated Boolean gates.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuits, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text specifies Boolean gates and
their evaluations. Defined here. -/
def value {I : Type*} (x : I → Bool) : Form I → Bool
  | .leaf i => x i | .gate op l r => op (value x l) (value x r)

/-- **The lookup returns the fault-free output at a positional site, or none outside the tree.**
False descends left, true descends right, and the empty address names the root.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuits, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies the gate model.
Defined here. -/
def site {I : Type*} (x : I → Bool) : Form I → List Bool → Option Bool
  | t,[] => some (value x t) | .leaf _,_::_ => none
  | .gate _ l r,b::s => site x (if b then r else l) s

/-- **A forced output changes only the addressed occurrence before its ancestors are evaluated.**
For a nonexistent address this operation leaves the ordinary output unchanged.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuits, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives Boolean evaluation
semantics. Defined here. -/
def force {I : Type*} (x : I → Bool) (v : Bool) : Form I → List Bool → Bool
  | _,[] => v | .leaf i,_::_ => x i
  | .gate op l r,false::s => op (force x v l s) (value x r)
  | .gate op l r,true::s => op (value x l) (force x v r s)

/-- **The live set contains exactly the occurrences whose inversion can reach the root.**
At a fixed input a child's liveness also requires that the parent distinguish the two
child values with the other child held at its evaluated bit.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuits, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text specifies the gate functions.
Defined here. -/
def live {I : Type*} (x : I → Bool) : Form I → Finset (List Bool)
  | .leaf _ => {[]}
  | .gate op l r => insert []
      ((if op false (value x r)≠op true (value x r) then (live x l).image (false::·) else ∅) ∪
      (if op (value x l) false≠op (value x l) true then (live x r).image (true::·) else ∅))

/-- **The live set tests each stuck-at fault exactly, including invalid addresses.**
For a stuck value $v$, the root changes precisely at a live address whose normal bit is
not $v$. The two stuck-at classes partition the live set: each live occurrence has
exactly one detectable stuck value for this input. Faults are single-site faults, not
simultaneous flips of all occurrences with the same input name.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, Boolean circuits, p. 102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives Boolean gate evaluation.
Proved here. -/
theorem classify {I : Type*} (x : I → Bool) (t : Form I) :
    (∀ s v,force x v t s≠value x t ↔ s ∈ live x t ∧ site x t s=some (!v)) ∧
    ((live x t).filter (fun s => force x false t s≠value x t)).card+
      ((live x t).filter (fun s => force x true t s≠value x t)).card=(live x t).card := by
  have bit (f : Bool → Bool) (a b : Bool) : f a≠f b ↔ f false≠f true ∧ a≠b := by
    cases a <;> cases b <;> simp [ne_comm]
  have law (u : Form I) (s : List Bool) (v : Bool) :
      force x v u s≠value x u ↔ s ∈ live x u ∧ site x u s=some (!v) := by
    induction u generalizing s with
    | leaf i => cases s <;> cases v <;> cases e : x i <;> simp [force,value,live,site,e]
    | gate op l r il ir => cases s with
      | nil => cases v <;> cases e : op (value x l) (value x r) <;> simp [force,value,live,site,e]
      | cons b s =>
        cases b
        · have key := bit (fun z => op z (value x r)) (force x v l s) (value x l)
          simp only [force,value]; rw [key,il]
          by_cases h : op false (value x r)≠op true (value x r) <;>
            by_cases g : op (value x l) false≠op (value x l) true <;> simp [live,site,h,g]
        · have key := bit (op (value x l)) (force x v r s) (value x r)
          simp only [force,value]; rw [key,ir]
          by_cases h : op false (value x r)≠op true (value x r) <;>
            by_cases g : op (value x l) false≠op (value x l) true <;> simp [live,site,h,g]
  have existsBit (u : Form I) (s : List Bool) (m : s ∈ live x u) : (site x u s).isSome := by
    induction u generalizing s with
    | leaf i => simp [live] at m; subst s; rfl
    | gate op l r il ir => cases s with
      | nil => rfl
      | cons b s => cases b <;> simp [live,site] at m ⊢ <;> split_ifs at m <;> simp_all
  refine ⟨law t,?_⟩
  rw [←card_union_of_disjoint (by apply disjoint_left.mpr; simp [law]; grind)]
  congr 1; ext s; simp only [mem_union,mem_filter,law]; constructor
  · tauto
  · intro m; have seen := existsBit t s m; cases z : site x t s <;> simp_all

end FormulaFault
