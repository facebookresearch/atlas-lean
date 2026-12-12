/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-! # Minimum-cost certificates for productive weighted binary derivations -/

@[expose] public section
namespace ParsePotential

/-- **A derivation tree records its nonterminal and nonnegative rule cost at each occurrence.**
Leaves use terminal rules and forks use ordered binary rules. A grammar can have several
terminal labels at one cost: here their identities are irrelevant to minimizing over all yields.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary productions, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
binary productions. Defined here. -/
inductive Tree (N : Type*) where
  | leaf (a : N) (c : Nat) | fork (a : N) (c : Nat) (l r : Tree N)

/-- **The root nonterminal is the conclusion of the tree's outermost production.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary productions, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
the binary parse model. Defined here. -/
def root {N : Type*} : Tree N → N
  | .leaf a _ | .fork a _ _ _ => a

/-- **Total cost charges each rule occurrence, including each terminal leaf.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary productions, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes individual production occurrences. Defined here. -/
def cost {N : Type*} : Tree N → Nat
  | .leaf _ c => c | .fork _ c l r => c+cost l+cost r

/-- **A valid tree uses only authorized terminal and binary rules.**
The two rule predicates need not be finite. This predicate accepts finite derivations
only, even when nonterminal dependencies are cyclic.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary productions, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
terminal and binary production forms. Defined here. -/
def Valid {N : Type*} (endRule : N → Nat → Prop) (bin : N → N → N → Nat → Prop) : Tree N → Prop
  | .leaf a c => endRule a c
  | .fork a c l r => bin a (root l) (root r) c ∧ Valid endRule bin l ∧ Valid endRule bin r

/-- **A feasible potential is at most each rule cost plus the potentials of its children.**
For terminal productions the sum over children is zero. Potentials and costs are natural numbers.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary productions, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the rule notation. Defined here. -/
def Feasible {N : Type*} (endRule : N → Nat → Prop) (bin : N → N → N → Nat → Prop) (v : N → Nat) :=
  (∀ a c,endRule a c → v a≤c) ∧ ∀ a l r c,bin a l r c → v a≤c+v l+v r

/-- **The slack list gives each local rule surplus relative to the chosen potential.**
Subtraction is truncated on naturals; for feasible potentials on valid trees every listed
subtraction already has a nonnegative integer value.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary productions, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
the parse-tree structure. Defined here. -/
def slacks {N : Type*} (v : N → Nat) : Tree N → List Nat
  | .leaf a c => [c-v a]
  | .fork a c l r => (c+v (root l)+v (root r)-v a)::(slacks v l++slacks v r)

/-- **Minimum derivation costs form the greatest feasible potential and certify all optimal trees.**
Assume every nonterminal has a finite valid derivation. The greatest feasible potential
is attained at each root. For any feasible potential the cost of a valid tree equals its
root potential plus the sum of its local slacks. For the greatest potential a tree is
optimal exactly when all its occurrences have zero slack. No acyclicity is needed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary productions, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives the
binary grammar model. Proved here. -/
theorem dual {N : Type*} (e : N → Nat → Prop) (b : N → N → N → Nat → Prop)
    (prod : ∀ a, ∃ t, root t = a ∧ Valid e b t) :
    ∃ d : N → Nat, Feasible e b d ∧ (∀ v,Feasible e b v → ∀ a,v a≤d a) ∧
    (∀ a,∃ t,root t=a ∧ Valid e b t ∧ cost t=d a) ∧
    (∀ v,Feasible e b v → ∀ t,Valid e b t → cost t=v (root t)+(slacks v t).sum) ∧
    ∀ t,Valid e b t → (cost t=d (root t) ↔ ∀ k ∈ slacks d t,k=0) := by
  classical
  have witness (a : N) : ∃ n,∃ t,root t=a ∧ Valid e b t ∧ cost t=n := by
    obtain ⟨t,h,j⟩ := prod a; exact ⟨_,t,h,j,rfl⟩
  let d (a : N) := Nat.find (witness a)
  have att (a : N) : ∃ t,root t=a ∧ Valid e b t ∧ cost t=d a := Nat.find_spec (witness a)
  have low (t : Tree N) (ok : Valid e b t) : d (root t)≤cost t :=
    Nat.find_min' (witness _) ⟨t,rfl,ok,rfl⟩
  have feasible : Feasible e b d := by
    constructor
    · intro a c h; exact low (.leaf a c) h
    · intro a l r c rule; obtain ⟨x,rx,vx,cx⟩ := att l; obtain ⟨y,ry,vy,cy⟩ := att r
      have ok : Valid e b (.fork a c x y) := ⟨by simpa [rx,ry] using rule,vx,vy⟩
      simpa [root,cost,cx,cy] using low _ ok
  have decomp (v : N → Nat) (f : Feasible e b v) (t : Tree N) (h : Valid e b t) :
      cost t=v (root t)+(slacks v t).sum := by
    induction t with
    | leaf a c => have := f.1 a c h; simp [cost,root,slacks]; omega
    | fork a c l r il ir =>
      obtain ⟨rule,hl,hr⟩ := h; have := f.2 _ _ _ _ rule
      change c+cost l+cost r=v a+_
      rw [il hl,ir hr]; simp only [slacks,List.sum_cons,List.sum_append]; omega
  refine ⟨d,feasible,?_,att,decomp,?_⟩
  · intro v f a; obtain ⟨t,rt,ok,c⟩ := att a; have eq := decomp v f t ok; rw [rt,c] at eq; omega
  · intro t ok; rw [decomp d feasible t ok,eq_comm,Nat.left_eq_add,List.sum_eq_zero_iff]

end ParsePotential
