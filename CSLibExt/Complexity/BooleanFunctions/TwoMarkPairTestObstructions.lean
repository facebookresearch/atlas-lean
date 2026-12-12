/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Graph obstructions to identifying two marked names by pair tests -/

@[expose] public section
namespace MarkEdges
open Finset

/-- **Pair tests see which named edges touch the marked set.**
A positive answer means that at least one endpoint is marked. Every available edge
is tested. Edges are undirected and have distinct endpoints in the criterion below.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies binary input queries.
The edge-test observation is local. Defined here. -/
def Same {V : Type*} (E : V → V → Prop) (S T : Finset V) :=
  ∀ a b,E a b → ((a ∈ S ∨ b ∈ S) ↔ (a ∈ T ∨ b ∈ T))

/-- **Confusable pairs give a three-vertex obstruction or an exterior-isolated four-set.**
For a simple test graph, two pairs sharing one name agree exactly when neither of
their two different names sees a neighbor outside the triple. Two disjoint pairs
agree exactly when neither pair is itself a tested edge and no tested edge exits
their union. Hence these are all obstructions to recognizing two marked names.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives Boolean queries. The
two-mark graph obstruction is local. Proved here. -/
theorem classify {V : Type*} [DecidableEq V] (E : V → V → Prop) (symm : ∀ {a b}, E a b → E b a)
    (irr : ∀ a, ¬ E a a) :
    let sealed := fun (A B : Finset V) => ∀ x ∈ A,∀ y,E x y → y ∈ B
    let triple := fun a b c => sealed {a,b} {a,b,c}
    let quad := fun a b c d => ¬E a b ∧ ¬E c d ∧ sealed {a,b,c,d} {a,b,c,d}
    (∀ a b c,a≠b → a≠c → b≠c → (Same E {a,c} {b,c} ↔ triple a b c)) ∧
      (∀ a b c d,a≠b → a≠c → a≠d → b≠c → b≠d → c≠d → (Same E {a,b} {c,d} ↔ quad a b c d)) := by
  classical
  intro sealed triple quad
  have basic (S T : Finset V) : Same E S T ↔
      (∀ x ∈ S \ T,∀ y,E x y → y ∈ T) ∧ (∀ x ∈ T \ S,∀ y,E x y → y ∈ S) := by
    constructor
    · intro h; constructor
      · intro x m y e; obtain ⟨xs,xt⟩ := mem_sdiff.mp m
        exact ((h x y e).1 (Or.inl xs)).resolve_left xt
      · intro x m y e; obtain ⟨xt,xs⟩ := mem_sdiff.mp m
        exact ((h x y e).2 (Or.inl xt)).resolve_left xs
    · rintro ⟨left,right⟩ x y edge; constructor
      · rintro (h|h)
        · by_cases v : x ∈ T; · exact Or.inl v
          exact Or.inr (left x (mem_sdiff.mpr ⟨h,v⟩) y edge)
        · by_cases v : y ∈ T; · exact Or.inr v
          exact Or.inl (left y (mem_sdiff.mpr ⟨h,v⟩) x (symm edge))
      · rintro (h|h)
        · by_cases v : x ∈ S; · exact Or.inl v
          exact Or.inr (right x (mem_sdiff.mpr ⟨h,v⟩) y edge)
        · by_cases v : y ∈ S; · exact Or.inr v
          exact Or.inl (right y (mem_sdiff.mpr ⟨h,v⟩) x (symm edge))
  constructor
  · intro a b c ab ac bc; rw [basic]; dsimp only [triple,sealed]
    simp only [mem_sdiff,mem_insert,mem_singleton]; grind
  · intro a b c d ab ac ad bc bd cd
    have ba : E b a → E a b := symm; have dc : E d c → E c d := symm
    rw [basic]; dsimp only [quad,sealed]; simp only [mem_sdiff,mem_insert,mem_singleton]; grind

end MarkEdges
