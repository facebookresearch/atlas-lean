/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! # Restrict a finite constraint system to the coordinates that occur -/

@[expose] public section

namespace IncidenceCoordinates

/-- **Variables named by at least one constraint slot.**
For $m$ constraints with $q$ argument positions each, the scope table gives the variable
name in each position. Repeated names are allowed. Its finite image counts distinct active
variables, not slots. Empty tables have empty image.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §18.2.3, Definition 18.11 and note 1, pp. 357–358,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This finite image realizes the removal
of unused variables. -/
def active {V : Type*} [DecidableEq V] {m q : Nat} (name : Fin m → Fin q → V) : Finset V :=
  Finset.univ.image (fun p : Fin m × Fin q => name p.1 p.2)

/-- **Relabel each argument position by its active variable.**
The new name carries the original variable and a certificate that it occurs. The local
predicate of each constraint is unchanged, so equal argument positions remain equal.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §18.2.3, Definition 18.11 and note 1, pp. 357–358,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The actual reindexing map is specified
here. -/
def compact {V : Type*} [DecidableEq V] {m q : Nat} (name : Fin m → Fin q → V)
    (i : Fin m) (j : Fin q) : {v // v ∈ active name} :=
  ⟨name i j,Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩⟩

/-- **The active variable bound and preservation of all check answers.**
Let each of $m$ constraints read $q$ positions and apply its own Boolean predicate to their
values. Given a default symbol in the value alphabet, exactly the same vectors of answers
are attainable before and after removing unused coordinates. There are at most $mq$ active
variables. The statement includes zero constraints and zero arity.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §18.2.3, Definition 18.11 and note 1, pp. 357–358,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives the slot bound;
preserving every attainable vector is proved here. -/
theorem preserves {V A : Type*} [DecidableEq V] {m q : Nat} (name : Fin m → Fin q → V)
    (test : Fin m → (Fin q → A) → Bool) (defaultValue : A) :
    (active name).card ≤ m*q ∧ ∀ target : Fin m → Bool,
    (∃ x : V → A, ∀ i, test i (fun j => x (name i j)) = target i) ↔
    (∃ y : {v // v ∈ active name} → A, ∀ i, test i (fun j => y (compact name i j)) = target i) := by
  constructor
  · exact (Finset.card_image_le.trans (by simp))
  · intro target; constructor
    · rintro ⟨x,h⟩; exact ⟨fun v => x v.1,h⟩
    · rintro ⟨y,h⟩
      let x : V → A := fun v => if hv : v ∈ active name then y ⟨v,hv⟩ else defaultValue
      refine ⟨x,fun i => ?_⟩
      have point (j : Fin q) : x (name i j) = y (compact name i j) := by
        dsimp only [x]; split
        · rfl
        · exact False.elim (by exact ‹name i j ∉ active name› (compact name i j).2)
      simpa only [point] using h i

end IncidenceCoordinates
