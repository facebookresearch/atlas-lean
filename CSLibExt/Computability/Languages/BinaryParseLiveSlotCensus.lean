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

/-! # Peak live-result slots and feasible order counts for binary parses -/

@[expose] public section
namespace ParseSlots
open Finset

/-- **A full binary parse is a leaf or an ordered pair of child parses.**
Only the shape matters for the space cost.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
specifies full binary parses. Defined here. -/
inductive Shape where
  | leaf | fork (l r : Shape)

/-- **A schedule annotates each fork with the child to evaluate first.**
False means left first. The ordered argument positions of the underlying operation are
unchanged. Even equal child subtrees give two positional order choices.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
the ordered children of a production. Defined here. -/
inductive Plan where
  | leaf | fork (rightFirst : Bool) (l r : Plan)
  deriving DecidableEq

/-- **A tagged product combines two independent child schedules.**
The Boolean records a scheduling decision at a single fork.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the ordered binary shape. Defined here. -/
def join (b : Bool) (L R : Finset Plan) := (L ×ˢ R).image (fun p => Plan.fork b p.1 p.2)

/-- **The schedules of a shape allow one independent order decision per fork.**
A leaf admits exactly one schedule.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
binary parse trees. Defined here. -/
def orders : Shape → Finset Plan
  | .leaf => {.leaf}
  | .fork l r => join false (orders l) (orders r) ∪ join true (orders l) (orders r)

/-- **The peak charges one retained result during evaluation of the second child.**
A leaf needs one slot. Combining the two child results may overwrite one slot. The model
assumes contiguous child evaluation without spills or recomputation.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the binary tree structure. Defined here. -/
def peak : Plan → Nat
  | .leaf => 1 | .fork false l r => max (peak l) (peak r+1)
  | .fork true l r => max (peak r) (peak l+1)

/-- **A fork with equal child requirements needs one extra slot, and otherwise takes the larger.**
The cost is evaluated recursively on the original shape.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes full binary parse trees. Defined here. -/
def slots : Shape → Nat
  | .leaf => 1 | .fork l r => max (slots l) (slots r)+(if slots l=slots r then 1 else 0)

/-- **The budget census counts all positional schedules that fit the supplied number of slots.**
The child running second has one fewer available slot. With no slots even a leaf cannot run.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
binary parses. Defined here. -/
def ways : Shape → Nat → Nat
  | .leaf,k => if k=0 then 0 else 1 | .fork _ _,0 => 0
  | .fork l r,k+1 => ways l (k+1)*ways r k+ways l k*ways r (k+1)

/-- **The computed requirement is attained, and the budget recurrence counts feasible schedules.**
For each supplied binary shape the peak is minimized over all positional child choices.
The count uses all schedules at or below the budget, not just schedules locally minimizing
every subtree; a slack budget can admit a locally suboptimal child order.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the binary production model. Proved here. -/
theorem census (t : Shape) :
    IsLeast {n | ∃ p ∈ orders t,peak p=n} (slots t) ∧
    ∀ k, ((orders t).filter (fun p => peak p≤k)).card=ways t k := by
  let fit (u : Shape) (k : Nat) := (orders u).filter (fun p => peak p≤k)
  have card (b : Bool) (L R : Finset Plan) : (join b L R).card=L.card*R.card := by
    unfold join; rw [card_image_of_injective,card_product]; rintro ⟨a,c⟩ ⟨d,e⟩ eq; simpa using eq
  have positive (p : Plan) : 0<peak p := by
    cases p with | leaf => decide | fork b l r => cases b <;> simp [peak]
  induction t with
  | leaf =>
    constructor
    · simp [orders,slots,peak,IsLeast,lowerBounds]
    · intro k; cases k <;> simp [orders,ways,Finset.filter_singleton,peak]
  | fork l r il ir =>
    obtain ⟨⟨p,pm,pv⟩,lowL⟩ := il.1; obtain ⟨⟨q,qm,qv⟩,lowR⟩ := ir.1; constructor
    · constructor
      · let b := decide (slots l<slots r); refine ⟨.fork b p q,?_,?_⟩
        · cases e : b <;> simp [orders,join,pm,qm]
        · dsimp [b]; by_cases e : slots l<slots r <;> by_cases eq : slots l=slots r <;>
            simp [e,eq,slots,peak,pv,qv] <;> omega
      · rintro n ⟨u,h,rfl⟩; simp only [orders,join,mem_union,mem_image,Prod.exists,mem_product] at h
        rcases h with ⟨a,c,⟨ml,mr⟩,rfl⟩|⟨a,c,⟨ml,mr⟩,rfl⟩ <;>
          have hl := lowL (show peak a ∈ _ from ⟨a,ml,rfl⟩) <;>
          have hr := lowR (show peak c ∈ _ from ⟨c,mr,rfl⟩) <;>
          by_cases eq : slots l=slots r <;> simp [eq,slots,peak] <;> omega
    · intro k; cases k with
      | zero => have empty : fit (.fork l r) 0=∅ := by ext p; simp [fit]; grind
                change (fit (.fork l r) 0).card=_; rw [empty]; rfl
      | succ k =>
        let L := join false (fit l (k+1)) (fit r k); let R := join true (fit l k) (fit r (k+1))
        have eq : fit (.fork l r) (k+1)=L ∪ R := by
          ext p; cases p with
          | leaf => simp [fit,L,R,orders,join]
          | fork b a c => cases b <;> simp [fit,L,R,orders,join,peak] <;> tauto
        have dis : Disjoint L R := by
          apply disjoint_left.mpr; rintro u hu hv; simp [L,R,join] at hu hv; grind
        change (fit (.fork l r) (k+1)).card=_; rw [eq,card_union_of_disjoint dis]; dsimp [L,R]
        simp only [card,fit,il.2,ir.2,ways]

end ParseSlots
