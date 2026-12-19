/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Orientation counts of binary parse shapes with labelled leaves -/

@[expose] public section
namespace OrientParse
open Finset

/-- **A parse shape retains terminal labels and two ordered children at each fork.**
The construction forgets nonterminal labels and does not impose a grammar on the shapes.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes binary parse trees. Defined here. -/
inductive Tree (A : Type*) where
  | leaf (a : A) | fork (l r : Tree A)
  deriving DecidableEq

/-- **Joins of two shape sets retain the first set on the left and the second on the right.**
Distinct ordered child pairs give distinct joined trees.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
ordered binary productions. Defined here. -/
def joins {A : Type*} [DecidableEq A] (S T : Finset (Tree A)) :=
  (S ×ˢ T).image (fun p => Tree.fork p.1 p.2)

/-- **The orientation set permits exchanging the children independently at every fork.**
Terminal labels are unchanged. Different swap instructions can yield the same output tree.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the ordered binary parse model. Defined here. -/
def orbit {A : Type*} [DecidableEq A] : Tree A → Finset (Tree A)
  | .leaf a => {.leaf a} | .fork l r => joins (orbit l) (orbit r) ∪ joins (orbit r) (orbit l)

/-- **An asymmetric fork has children admitting different sets of orientations.**
The count includes asymmetric forks below the root as well as the root if appropriate.
It compares unordered subtree types, not just their presented left-to-right forms.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
the underlying tree shapes. Defined here. -/
def asym {A : Type*} [DecidableEq A] : Tree A → Nat
  | .leaf _ => 0 | .fork l r => asym l+asym r+(if orbit l=orbit r then 0 else 1)

/-- **The number of distinct orientations is two to the number of asymmetric forks.**
Membership in a tree's orientation set is equivalent to equality of orientation sets.
Thus orientation sets partition all trees, and an exchange of equivalent but differently
presented children cannot double the number of distinct representatives.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes binary parse shapes. Proved here. -/
theorem multiplicity {A : Type*} [DecidableEq A] (t : Tree A) :
    (∀ u,u ∈ orbit t ↔ orbit u=orbit t) ∧ (orbit t).card=2^(asym t) := by
  have atFork (a b : Tree A) (S T : Finset (Tree A)) :
      Tree.fork a b ∈ joins S T ↔ a ∈ S ∧ b ∈ T := by simp [joins]
  have joined (S T : Finset (Tree A)) : (joins S T).card=S.card*T.card := by
    unfold joins; rw [card_image_of_injective,card_product]
    rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa using h
  have refl (u : Tree A) : u ∈ orbit u := by
    induction u with
    | leaf a => simp [orbit]
    | fork l r il ir => exact mem_union_left _ ((atFork ..).2 ⟨il,ir⟩)
  have closed (v u : Tree A) (h : u ∈ orbit v) : orbit u=orbit v := by
    induction v generalizing u with
    | leaf a => have e : u=.leaf a := by simpa [orbit] using h
                rw [e]
    | fork l r il ir => cases u with
      | leaf a => simp [orbit,joins] at h
      | fork a b => simp only [orbit,mem_union,atFork] at h ⊢
                    rcases h with ⟨x,y⟩|⟨y,x⟩
                    · rw [il a x,ir b y]
                    · rw [il b x,ir a y,Finset.union_comm]
  refine ⟨fun u => ⟨closed _ _,fun h => h ▸ refl u⟩,?_⟩
  induction t with
  | leaf a => simp [asym,orbit]
  | fork l r il ir =>
    by_cases same : orbit l=orbit r
    · simp only [orbit,asym,same,ite_true,union_self,Nat.add_zero,joined,pow_add,←il,←ir]
    · have dis : Disjoint (joins (orbit l) (orbit r)) (joins (orbit r) (orbit l)) := by
        apply Finset.disjoint_left.mpr; intro u h j; cases u with
        | leaf a => simp [joins] at h
        | fork a b =>
          exact same ((closed l a ((atFork ..).1 h).1).symm.trans (closed r a ((atFork ..).1 j).1))
      simp only [orbit,asym,ite_eq_right same,card_union_of_disjoint dis,joined,il,ir,
        pow_succ,pow_add]
      ring

end OrientParse
