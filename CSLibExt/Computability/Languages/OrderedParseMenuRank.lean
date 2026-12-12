/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! # Indexing witnesses of a finite parse menu -/

@[expose] public section
namespace ParseRank

/-- **A finite parse menu offers failure, a terminal leaf, alternatives, or child pairs.**
Selecting an alternative retains its tag even when the two choices yield the same word.
The menu is already finite and unfolded; it is not a recursive grammar.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
binary parse trees. Defined here. -/
inductive Menu (A : Type*) where
  | fail | leaf (a : A) | alt (l r : Menu A) | pair (l r : Menu A)

/-- **A derivation chooses one alternative at a sum and both children at a pair.**
There are no witnesses for failure and exactly one for a terminal leaf.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
binary parse trees. Defined here. -/
def Deriv {A : Type*} : Menu A → Type
  | .fail => Empty | .leaf _ => Unit | .alt l r => Sum (Deriv l) (Deriv r)
  | .pair l r => Deriv l × Deriv r

/-- **The size is the number of positional derivations in the supplied menu.**
Distinct branch choices count separately, including when terminal labels are repeated.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
binary parse trees. Defined here. -/
def size {A : Type*} : Menu A → Nat
  | .fail => 0 | .leaf _ => 1 | .alt l r => size l+size r | .pair l r => size l*size r

/-- **The yield lists the terminal labels of one derivation in order.**
This forgets which side of a choice was selected. It can therefore identify witnesses
that have different indices in the menu.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
binary parse trees. Defined here. -/
def yieldOf {A : Type*} : (t : Menu A) → Deriv t → List A
  | .fail,x => nomatch x | .leaf a,_ => [a]
  | .alt l _,.inl x => yieldOf l x | .alt _ r,.inr y => yieldOf r y
  | .pair l r,(x,y) => yieldOf l x++yieldOf r y

/-- **The parse-rank equivalence gives a dense zero-based interval of derivation indices.**
At an alternative the right interval starts after the whole left interval. At a pair the
right index varies fastest. A menu of zero size has neither witnesses nor legal indices.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
binary parse trees. Defined here. -/
def index {A : Type*} : (t : Menu A) → Deriv t ≃ Fin (size t)
  | .fail => (Equiv.equivOfIsEmpty Empty (Fin 0))
  | .leaf _ => (show Unit ≃ Fin 1 from {
      toFun := fun _ => 0
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun _ => Subsingleton.elim .. })
  | .alt l r => ((index l).sumCongr (index r)).trans finSumFinEquiv
  | .pair l r => ((index l).prodCongr (index r)).trans finProdFinEquiv

/-- **A natural index selects one derivation or lies beyond the menu.**
The selected value is a derivation rather than only its terminal word. This preserves
ambiguity when the menu has repeated yields.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
binary parse trees. Defined here. -/
def select {A : Type*} (t : Menu A) (i : Nat) : Option (Deriv t) :=
  if h : i < size t then some ((index t).symm ⟨i,h⟩) else none

/-- **Selection inverts the rank, with consecutive alternative intervals and mixed-radix pairs.**
For a pair the numeric index equals the right index plus the right size times the left
index. Every positional derivation has a unique index even if several of them have the
same terminal word. This concerns a given finite menu, not general parser complexity.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
binary parse trees. Proved here. -/
theorem numbering {A : Type*} (t l r : Menu A) :
    (∀ i x, select t i=some x ↔ (index t x).val=i) ∧
    (∀ i, select t i=none ↔ size t ≤ i) ∧
    (∀ x : Deriv l, ((index (.alt l r)) (.inl x)).val=(index l x).val) ∧
    (∀ y : Deriv r, ((index (.alt l r)) (.inr y)).val=size l+(index r y).val) ∧
    ∀ (x : Deriv l) (y : Deriv r),
      (index (.pair l r) (x,y)).val=(index r y).val+size r*(index l x).val := by
  refine ⟨?_,?_,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  · intro i x; unfold select; split
    next h => simp only [Option.some.injEq]; constructor
              · rintro rfl; simp
              · intro e; apply (index t).injective; simp only [Equiv.apply_symm_apply]
                exact Fin.ext e.symm
    next h => simp only [reduceCtorEq,false_iff]; intro e; have := (index t x).isLt; omega
  · intro i; unfold select; split <;> simp_all

end ParseRank
