/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Inside and outside weights for a specified parse occurrence -/

@[expose] public section
namespace ParseHole

/-- **An ordered binary production shape carries terminal symbols at its leaves.**
The nonterminal labels are not part of the shape; the same shape can admit several
distinct derivations in a grammar. There are no empty or unit productions in this model.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary and terminal productions, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text specifies
binary and terminal rules. Proved here. -/
inductive Shape (A : Type*) where
  | leaf (a : A) | node (l r : Shape A)

/-- **A context is a binary shape with one distinguished subtree missing.**
The missing occurrence can be at the root or within either child. The sibling subtree at
each enclosing node is fixed, including its terminal labels.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary and terminal productions, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text specifies
binary and terminal rules. Proved here. -/
inductive Ctx (A : Type*) where
  | hole | left (c : Ctx A) (r : Shape A) | right (l : Shape A) (c : Ctx A)

/-- **Filling a context puts a specified shape in its distinguished position.**
All sibling subtrees retain their original positions and labels.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary and terminal productions, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text specifies
binary and terminal rules. Proved here. -/
def fill {A : Type*} : Ctx A → Shape A → Shape A
  | .hole,t => t | .left c r,t => .node (fill c t) r | .right l c,t => .node l (fill c t)

/-- **The inside weight counts derivations of a fixed shape with a specified root label.**
The nonterminal alphabet is finite. Terminal and binary rules have natural multiplicities;
a zero multiplicity excludes the rule. Left and right children are distinguished.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary and terminal productions, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text specifies
binary and terminal rules. Proved here. -/
def inside {A Q : Type*} [Fintype Q] (term : Q → A → Nat) (rule : Q → Q → Q → Nat) :
    Shape A → Q → Nat
  | .leaf a,q => term q a
  | .node l r,q => ∑ i, ∑ j, rule q i j*inside term rule l i*inside term rule r j

/-- **The outside weight counts the contexts compatible with a specified hole label.**
Root labels carry the supplied natural weights. The context includes every production
except those inside the missing subtree; the root context has outside weight equal to
the supplied root vector.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary and terminal productions, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text specifies
binary and terminal rules. Proved here. -/
def outside {A Q : Type*} [Fintype Q] (term : Q → A → Nat) (rule : Q → Q → Q → Nat) :
    Ctx A → (Q → Nat) → Q → Nat
  | .hole,v => v
  | .left c r,v => outside term rule c (fun i => ∑ q, ∑ j, v q*rule q i j*inside term rule r j)
  | .right l c,v => outside term rule c (fun j => ∑ q, ∑ i, v q*rule q i j*inside term rule l i)

/-- **A marked context accepts an arbitrary vector of weights at its hole.**
A zero weight forbids that label at the marked occurrence only. All other occurrences
retain their original grammar weights, including ones with identical subtree shapes.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary and terminal productions, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text specifies
binary and terminal rules. Proved here. -/
def weighted {A Q : Type*} [Fintype Q] (term : Q → A → Nat) (rule : Q → Q → Q → Nat) :
    Ctx A → (Q → Nat) → Q → Nat
  | .hole,z => z
  | .left c r,z => fun q => ∑ i, ∑ j, rule q i j*weighted term rule c z i*inside term rule r j
  | .right l c,z => fun q => ∑ i, ∑ j, rule q i j*inside term rule l i*weighted term rule c z j

private theorem adjoint {A Q : Type*} [Fintype Q] (term : Q → A → Nat) (rule : Q → Q → Q → Nat)
    (c : Ctx A) (z v : Q → Nat) :
    (∑ q, v q*weighted term rule c z q)=∑ q, outside term rule c v q*z q := by
  induction c generalizing v with
  | hole => rfl
  | left c r ih => rw [outside,←ih,weighted]; simp only [Finset.mul_sum,Finset.sum_mul]
                   rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
                   apply Finset.sum_congr rfl; intro q _
                   apply Finset.sum_congr rfl; intro j _; ring
  | right l c ih => rw [outside,←ih,weighted]; simp only [Finset.mul_sum,Finset.sum_mul]
                    conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
                    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
                    apply Finset.sum_congr rfl; intro q _
                    apply Finset.sum_congr rfl; intro i _; ring

/-- **The inside and outside vectors give the exact weight after filling the hole.**
For any finite label alphabet, natural rule multiplicities and root weights, the total
root-weighted count equals the sum of the products at the possible hole labels. The
summand for one specified label is its contribution; no uniqueness of a derivation or
distinctness of repeated terminal symbols is assumed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary and terminal productions, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text specifies
binary and terminal rules. Proved here. -/
theorem pairing {A Q : Type*} [Fintype Q] (term : Q → A → Nat) (rule : Q → Q → Q → Nat)
    (c : Ctx A) (t : Shape A) (v : Q → Nat) :
    (∑ q, v q*inside term rule (fill c t) q)=∑ q, outside term rule c v q*inside term rule t q := by
  have agree (d : Ctx A) : weighted term rule d (inside term rule t)=
      inside term rule (fill d t) := by
    induction d with
    | hole => rfl
    | left d r ih => funext q; simp [weighted,fill,inside,ih]
    | right l d ih => funext q; simp [weighted,fill,inside,ih]
  simpa only [agree] using adjoint term rule c (inside term rule t) v

/-- **The weight of derivations with a prescribed hole label is a single product.**
For a finite label alphabet with decidable equality, require the missing subtree to have
root label $i$. Its total root-weighted contribution is its inside weight at $i$ times
the context's outside weight at $i$; all other hole labels have zero weight.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary and terminal productions, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text specifies
binary and terminal rules. Proved here. -/
theorem marked {A Q : Type*} [Fintype Q] [DecidableEq Q] (term : Q → A → Nat)
    (rule : Q → Q → Q → Nat) (c : Ctx A) (t : Shape A) (v : Q → Nat) (i : Q) :
    (∑ q, v q*weighted term rule c (fun j => if j=i then inside term rule t j else 0) q)=
      outside term rule c v i*inside term rule t i := by
  rw [adjoint]; simp [mul_ite]

end ParseHole
