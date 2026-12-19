/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic

/-! # Pointed fringe templates in ordered binary parse shapes -/

@[expose] public section
namespace FringeCount
open BinaryTree Finset

/-- **A site is a left/right address whose entire subtree equals the given template.**
The empty address is the root. A leaf is the empty binary tree, and no address properly
below a leaf is present. Multiple equal subtrees in one shape have different addresses.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered full binary parse shapes. Defined here. -/
def sites (v : BinaryTree Unit) : BinaryTree Unit → Finset (List Bool)
  | nil => if v=nil then {[]} else ∅
  | node _ l r => (if v=node () l r then {[]} else ∅) ∪
      ((sites v l).image (false::·) ∪ (sites v r).image (true::·))

/-- **Grafting replaces the subtree at a valid address with a supplied tree.**
An invalid descent past a leaf is ignored. The counting theorem uses only valid addresses.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives the
binary child positions. Defined here. -/
def graft (v : BinaryTree Unit) : BinaryTree Unit → List Bool → BinaryTree Unit
  | _,[] => v | nil,_::_ => nil
  | node x l r,false::p => node x (graft v l p) r
  | node x l r,true::p => node x l (graft v r p)

/-- **The total number of marked occurrences depends only on template size.**
For a template with $p$ internal nodes, sum over the ordered full binary shapes with
$n+p$ internal nodes. Occurrences, not merely shapes containing an occurrence, number
$(n+1)C_n$, where $C_n$ is the Catalan number. Replacing the occurrence by a leaf is
invertible at its marked address. The formula also counts all leaves for a leaf template.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parse trees. Proved here. -/
theorem total (v : BinaryTree Unit) (n : Nat) :
    (∀ t p,p ∈ sites v t → p ∈ sites nil (graft nil t p) ∧ graft v (graft nil t p) p=t) ∧
    (∑ t ∈ treesOfNumNodesEq (n+v.numNodes),(sites v t).card)=(n+1)*catalan n := by
  have root (x y : BinaryTree Unit) : [] ∈ sites x y ↔ x=y := by
    cases y <;> simp [sites] <;> split_ifs <;> simp_all
  have child (x l r : BinaryTree Unit) (b : Bool) (p : List Bool) :
      b::p ∈ sites x (node () l r) ↔ p ∈ sites x (if b then r else l) := by
    cases b <;> simp [sites] <;> split_ifs <;> simp
  have atRoot (x y : BinaryTree Unit) : graft y x []=y := by cases x <;> rfl
  have replace (x y t : BinaryTree Unit) (p : List Bool) (m : p ∈ sites x t) :
      p ∈ sites y (graft y t p) ∧ graft x (graft y t p) p=t ∧
        (graft y t p).numNodes+x.numNodes=t.numNodes+y.numNodes := by
    induction p generalizing t with
    | nil => have e := (root ..).1 m; subst t
             simp only [atRoot]
             exact ⟨(root y y).2 rfl,trivial,Nat.add_comm ..⟩
    | cons b p ih => cases t with
      | nil => simp [sites] at m; split_ifs at m <;> simp at m
      | node z l r => cases z; rw [child] at m; cases b
                      · obtain ⟨mp,rev,sz⟩ := ih l m
                        refine ⟨(child ..).2 mp,by simp [graft,rev],?_⟩
                        simp only [graft,numNodes]; omega
                      · obtain ⟨mp,rev,sz⟩ := ih r m
                        refine ⟨(child ..).2 mp,by simp [graft,rev],?_⟩
                        simp only [graft,numNodes]; omega
  have leaves (t : BinaryTree Unit) : (sites nil t).card=t.numNodes+1 := by
    induction t with
    | nil => simp [sites,numNodes]
    | node z l r il ir =>
      cases z; simp only [sites,reduceCtorEq,ite_false,empty_union,numNodes]
      rw [card_union_of_disjoint (by apply disjoint_left.mpr; simp),
        card_image_of_injective _ List.cons_injective,card_image_of_injective _ List.cons_injective]
      omega
  let big := (treesOfNumNodesEq (n+v.numNodes)).sigma (sites v)
  let small := (treesOfNumNodesEq n).sigma (sites nil)
  have bij : big.card=small.card := by
    refine card_bij' (fun p _ => ⟨graft nil p.1 p.2,p.2⟩) (fun p _ => ⟨graft v p.1 p.2,p.2⟩)
      ?_ ?_ ?_ ?_
    · rintro ⟨t,p⟩ m; obtain ⟨sz,pm⟩ := mem_sigma.mp m
      obtain ⟨hit,_,w⟩ := replace v nil t p pm; have e := mem_treesOfNumNodesEq.mp sz
      change t.numNodes=n+v.numNodes at e
      exact mem_sigma.mpr ⟨mem_treesOfNumNodesEq.mpr (by
        change (graft nil t p).numNodes=n; simp only [numNodes] at w; omega),hit⟩
    · rintro ⟨t,p⟩ m; obtain ⟨sz,pm⟩ := mem_sigma.mp m
      obtain ⟨hit,_,w⟩ := replace nil v t p pm; have e := mem_treesOfNumNodesEq.mp sz
      change t.numNodes=n at e
      exact mem_sigma.mpr ⟨mem_treesOfNumNodesEq.mpr (by
        change (graft v t p).numNodes=n+v.numNodes; simp only [numNodes] at w; omega),hit⟩
    · rintro ⟨t,p⟩ m; have e := (replace v nil t p (mem_sigma.mp m).2).2.1
      exact congrArg (fun t => Sigma.mk t p) e
    · rintro ⟨t,p⟩ m; have e := (replace nil v t p (mem_sigma.mp m).2).2.1
      exact congrArg (fun t => Sigma.mk t p) e
  refine ⟨fun t p m => ⟨(replace v nil t p m).1,(replace v nil t p m).2.1⟩,?_⟩
  dsimp [big,small] at bij; rw [card_sigma,card_sigma] at bij; rw [bij]
  calc _ = ∑ _ ∈ treesOfNumNodesEq n,(n+1) := by
             apply sum_congr rfl; intro t tm; rw [leaves,mem_treesOfNumNodesEq.mp tm]
       _ = _ := by simp [treesOfNumNodesEq_card_eq_catalan,mul_comm]

end FringeCount
