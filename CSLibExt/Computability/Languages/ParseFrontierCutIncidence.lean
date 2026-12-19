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

/-! # Stopping occurrences on partial expansion frontiers of binary parse shapes -/

@[expose] public section
namespace TreeFrontier
open Finset

/-- **A binary parse shape is either a terminal occurrence or an ordered pair of subparses.**
Labels and yields are ignored; equal-shaped children still occupy different addresses.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes binary parse trees. Defined here. -/
inductive Shape where
  | leaf | fork (l r : Shape)
  deriving DecidableEq

/-- **The cuts of a shape are its possible partial-expansion shapes.**
A stopped occurrence is a leaf of the cut. At a fork one can stop immediately or retain
both ordered children and choose their cuts independently.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
the ordered binary branching model. Defined here. -/
def cuts : Shape → Finset Shape
  | .leaf => {.leaf}
  | .fork l r => insert .leaf (((cuts l) ×ˢ (cuts r)).image (fun p => .fork p.1 p.2))

/-- **An address is on a frontier if it reaches a leaf of that cut shape.**
False selects the left child and true the right. Descending below a leaf never succeeds.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
ordered binary parses. Defined here. -/
def stops : Shape → List Bool → Bool
  | .leaf,[] => true | .leaf,_::_ => false | .fork _ _,[] => false
  | .fork l _,false::s => stops l s | .fork _ r,true::s => stops r s

/-- **The incidence value along an address multiplies the cut counts of untouched siblings.**
Stopping at the root has multiplicity one. An address not belonging to the given full
tree has multiplicity zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
binary parse shapes. Defined here. -/
def incidence : Shape → List Bool → Nat
  | _,[] => 1 | .leaf,_::_ => 0
  | .fork l r,false::s => incidence l s*(cuts r).card
  | .fork l r,true::s => (cuts l).card*incidence r s

/-- **The incidence counts cuts stopping at an occurrence and conserves mass on a leaf path.**
Along a path to a leaf in the full parse, summing the incidences of every prefix address,
including the empty prefix and the full path, gives the total number of distinct cuts.
The two claims refer to a fixed parse tree, not all parses of a word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
the binary parse shape. Proved here. -/
theorem count (t : Shape) (a : List Bool) :
    ((cuts t).filter (fun c => stops c a)).card=incidence t a ∧
    (stops t a=true → (a.inits.map (incidence t)).sum=(cuts t).card) := by
  let F (p : Shape × Shape) := Shape.fork p.1 p.2
  have inj : Function.Injective F := by rintro ⟨_,_⟩ ⟨_,_⟩ e; simpa [F] using e
  have absent (S : Finset (Shape × Shape)) : Shape.leaf ∉ S.image F := by simp [F]
  have branch (l r : Shape) : (cuts (.fork l r)).card=1+(cuts l).card*(cuts r).card := by
    change (insert .leaf (((cuts l) ×ˢ (cuts r)).image F)).card=_
    rw [card_insert_of_notMem (absent _),card_image_of_injective _ inj,card_product,Nat.add_comm]
  have one (u : Shape) : .leaf ∈ cuts u := by cases u <;> simp [cuts]
  have root (u : Shape) : ((cuts u).filter (fun c => stops c [])).card=1 := by
    have eq : (cuts u).filter (fun c => stops c [])={.leaf} := by
      ext c; cases c <;> simp [stops,one]
    rw [eq,card_singleton]
  induction t generalizing a with
  | leaf => cases a with
    | nil => exact ⟨root _,by simp [incidence,cuts]⟩
    | cons b a => simp [cuts,stops,incidence]
  | fork l r il ir => cases a with
    | nil => simp [root,incidence,stops]
    | cons b a =>
      cases b
      · have eq : ((cuts (.fork l r)).filter (fun c => stops c (false::a)))=
            (((cuts l).filter (fun c => stops c a)) ×ˢ (cuts r)).image F := by
          ext c; cases c <;> simp [cuts,F,stops,and_assoc,and_left_comm,and_comm]
        rw [eq,card_image_of_injective _ inj,card_product,(il a).1]; refine ⟨rfl,?_⟩
        intro h; rw [List.inits_cons,branch]
        simp only [List.map_cons,List.map_map,Function.comp_def,incidence,List.sum_cons]
        have scale (xs : List (List Bool)) :
            (xs.map (fun s => incidence l s*(cuts r).card)).sum=
              (xs.map (incidence l)).sum*(cuts r).card := by
          induction xs with | nil => simp | cons x xs ih => simp [ih,add_mul]
        rw [scale,(il a).2 h]
      · have eq : ((cuts (.fork l r)).filter (fun c => stops c (true::a)))=
            ((cuts l) ×ˢ ((cuts r).filter (fun c => stops c a))).image F := by
          ext c; cases c <;> simp [cuts,F,stops,and_assoc,and_comm]
        rw [eq,card_image_of_injective _ inj,card_product,(ir a).1]; refine ⟨rfl,?_⟩
        intro h; rw [List.inits_cons,branch]
        simp only [List.map_cons,List.map_map,Function.comp_def,incidence,List.sum_cons]
        have scale (xs : List (List Bool)) :
            (xs.map (fun s => (cuts l).card*incidence r s)).sum=
              (cuts l).card*(xs.map (incidence r)).sum := by
          induction xs with | nil => simp | cons x xs ih => simp [ih,mul_add]
        rw [scale,(ir a).2 h]

end TreeFrontier
