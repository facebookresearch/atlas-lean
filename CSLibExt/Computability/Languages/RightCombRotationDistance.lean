/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Exact serial rotation distance to the right comb -/

@[expose] public section
namespace CombRotation

/-- **An ordered binary shape carries a terminal label at each leaf.**
Internal forks are unlabelled; changes of bracketing retain terminal order.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes binary parses. Defined here. -/
inductive Tree (A : Type*) where
  | leaf (a : A) | fork (l r : Tree A)
  deriving DecidableEq

/-- **The yield lists the leaf labels from left to right.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the order of a binary production. Defined here. -/
def yieldOf {A : Type*} : Tree A → List A
  | .leaf a => [a] | .fork l r => yieldOf l++yieldOf r

/-- **The fork profile counts all forks and, separately, forks on the right spine.**
The right spine follows right children until a leaf is reached. Both counts are zero
at a leaf.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives full
binary tree shapes. Defined here. -/
def profile {A : Type*} : Tree A → Nat × Nat
  | .leaf _ => (0,0) | .fork l r => ((profile l).1+(profile r).1+1,(profile r).2+1)

/-- **One right rotation may occur at the root or at one descendant.**
The rotation direction is fixed. No grammar rule labels or rule availability constraints
are checked; this relation is solely on ordered shapes with labelled leaves.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the binary tree model. Defined here. -/
inductive Turn {A : Type*} : Tree A → Tree A → Prop where
  | root (a b c) : Turn (.fork (.fork a b) c) (.fork a (.fork b c))
  | left {x y} (r) : Turn x y → Turn (.fork x r) (.fork y r)
  | right (l) {x y} : Turn x y → Turn (.fork l x) (.fork l y)

/-- **A trace of length $k$ executes exactly $k$ individual right rotations.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text provides
the binary shape setting. Defined here. -/
inductive Path {A : Type*} : Nat → Tree A → Tree A → Prop where
  | nil (x) : Path 0 x x | cons {x y z k} : Turn x y → Path k y z → Path (k+1) x z

/-- **A comb has no fork outside its right spine.**
Equivalently each left child is a leaf; labels and the final rightmost leaf are unrestricted.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
full binary trees. Defined here. -/
def Normal {A : Type*} : Tree A → Prop
  | .leaf _ => True | .fork (.leaf _) r => Normal r | .fork (.fork _ _) _ => False

/-- **The minimum right-rotation count is the number of forks strictly off the initial spine.**
Every reachable target has the same leaf yield as its source. A right comb is attainable
at the stated length, and any trace ending in a right comb has at least that many turns.
The original shape need not have distinct leaf labels.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes ordered parse trees. Proved here. -/
theorem distance {A : Type*} (s : Tree A) :
    (∀ k t,Path k s t → yieldOf s=yieldOf t) ∧
    IsLeast {k | ∃ t,Normal t ∧ Path k s t} ((profile s).1-(profile s).2) := by
  let d (t : Tree A) := (profile t).1-(profile t).2
  have le (t : Tree A) : (profile t).2≤(profile t).1 := by
    induction t <;> simp_all [profile]; omega
  have zero (t : Tree A) : Normal t ↔ d t=0 := by
    induction t with
    | leaf a => simp [Normal,d,profile]
    | fork l r il ir => cases l with
      | leaf a => simpa only [Normal,d,profile,Nat.zero_add,Nat.add_sub_add_right] using ir
      | fork a b =>
        have bound := le r; change False ↔ _
        simp only [false_iff,d,profile]; omega
  have step {x y : Tree A} (h : Turn x y) : yieldOf x=yieldOf y ∧
      (profile x).1=(profile y).1 ∧ (profile x).2≤(profile y).2 ∧
      (profile y).2≤(profile x).2+1 := by
    induction h <;> simp_all [profile,yieldOf,List.append_assoc]; omega
  have progress (t : Tree A) (pos : 0<d t) : ∃ u,Turn t u ∧ d u+1=d t := by
    induction t with
    | leaf a => simp [d,profile] at pos
    | fork l r il ir => cases l with
      | leaf a =>
        have eq : d (.fork (.leaf a) r)=d r := by simp [d,profile]
        obtain ⟨u,h,z⟩ := ir (eq ▸ pos)
        exact ⟨_,Turn.right (.leaf a) h,by simpa [d,profile] using z⟩
      | fork a b =>
        refine ⟨_,Turn.root a b r,?_⟩; have h := le r; simp only [d,profile]; omega
  have attain (v : Tree A) : ∃ t,Normal t ∧ Path (d v) v t := by
    generalize e : d v=k; induction k generalizing v with
    | zero => exact ⟨v,(zero v).2 e,.nil _⟩
    | succ k ih => obtain ⟨u,h,z⟩ := progress v (by omega); obtain ⟨t,nt,p⟩ := ih u (by omega)
                   exact ⟨t,nt,.cons h p⟩
  have path {k : Nat} {x y : Tree A} (p : Path k x y) : yieldOf x=yieldOf y ∧ d x≤d y+k := by
    induction p with
    | nil => exact ⟨rfl,by omega⟩
    | cons h p ih => obtain ⟨same,n,lo,hi⟩ := step h; refine ⟨same.trans ih.1,?_⟩
                     dsimp [d] at *; omega
  refine ⟨fun _ _ p => (path p).1,attain s,?_⟩; rintro k ⟨t,nt,p⟩
  have h := (path p).2; rw [(zero t).1 nt,Nat.zero_add] at h; exact h

end CombRotation
