/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Tree.Basic
import Mathlib.Tactic

/-! # Recognizing uniform substitution at every leaf of a binary parse -/

@[expose] public section
namespace TreeDiv
open BinaryTree

/-- **Uniform substitution places a fresh copy of one binary template at each outer leaf.**
An empty binary tree denotes a terminal and each internal node has two ordered children.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered full binary parse shapes. Defined here. -/
def fill (v : BinaryTree Unit) : BinaryTree Unit → BinaryTree Unit
  | nil => v | node _ l r => node () (fill v l) (fill v r)

/-- **Right division returns the outer skeleton exactly when the proposed template fits.**
An exact template match contracts to a single leaf. Otherwise both children of an internal node
must divide exactly. Failure means there is no complete uniform contraction.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the underlying binary shape. Defined here. -/
def divide (v : BinaryTree Unit) (t : BinaryTree Unit) : Option (BinaryTree Unit) :=
  if t=v then some nil else match t with
    | nil => none
    | node _ l r => do let x ← divide v l; let y ← divide v r; return node () x y
termination_by t

/-- **Successive divisions recognize composite templates in their required order.**
Uniform substitution is injective in its outer skeleton, including a one-leaf template.
First dividing by the innermost template, then dividing the result by the outer template,
is the same partial operation as dividing by their composite. The recovered skeleton's
leaf count times the template's leaf count equals the original leaf count.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the binary parse model. Proved here. -/
theorem division (v u t : BinaryTree Unit) :
    (∀ s,divide v t=some s ↔ fill v s=t) ∧ Function.Injective (fill v) ∧
    (divide (fill v u) t=(divide v t).bind (divide u)) ∧
    ∀ s,divide v t=some s → t.numLeaves=s.numLeaves*v.numLeaves := by
  have leaves (s p : BinaryTree Unit) : (fill p s).numLeaves=s.numLeaves*p.numLeaves := by
    induction s with
    | nil => simp [fill,numLeaves]
    | node x l r il ir => simp [fill,numLeaves,il,ir,Nat.add_mul]
  have pos (s : BinaryTree Unit) : 0<s.numLeaves := by induction s <;> simp_all [numLeaves]
  have atop (p : BinaryTree Unit) : divide p p=some nil := by
    cases p <;> rw [divide,ite_eq_left rfl]
  have recover (s p : BinaryTree Unit) : divide p (fill p s)=some s := by
    induction s with
    | nil => exact atop p
    | node x l r il ir =>
      cases x; have ne : node () (fill p l) (fill p r)≠p := by
        intro eq; have sz := congrArg numLeaves eq
        simp only [numLeaves,leaves] at sz; have := pos l; have := pos r; have := pos p; nlinarith
      simp [fill,divide,ne,il,ir]
  have sound (s p q : BinaryTree Unit) (ok : divide p s=some q) : fill p q=s := by
    induction s generalizing q with
    | nil => by_cases e : (nil : BinaryTree Unit)=p
             · subst p; rw [atop] at ok; cases ok; rfl
             · simp [divide,e] at ok
    | node x l r il ir =>
      cases x; by_cases e : node () l r=p
      · rw [divide,ite_eq_left e] at ok; cases ok; exact e.symm
      · rw [divide,ite_eq_right e] at ok
        cases L : divide p l with
        | none => simp [L] at ok
        | some a => cases R : divide p r with
          | none => simp [L,R] at ok
          | some b => have root : node () a b=q := by simpa [L,R] using ok
                      subst q; simp only [fill,il a L,ir b R]
  have factor (s p q : BinaryTree Unit) : divide p s=some q ↔ fill p q=s :=
    ⟨sound s p q,fun eq => eq ▸ recover q p⟩
  have compose (s : BinaryTree Unit) : fill (fill v u) s=fill v (fill u s) := by
    induction s <;> simp_all [fill]
  refine ⟨fun s => factor t v s,?_,?_,fun s h => (sound t v s h) ▸ leaves s v⟩
  · intro a b eq; have h := congrArg (divide v) eq; simpa only [recover,Option.some.injEq] using h
  · cases a : divide (fill v u) t with
    | some z => have eq := (factor ..).1 a; rw [compose] at eq
                rw [(factor ..).2 eq]; simp [recover]
    | none => cases b : divide v t with
      | none => rfl
      | some y => cases c : divide u y with
        | none => exact c.symm
        | some z => have e := (factor ..).1 b; have f := (factor ..).1 c
                    have h : fill (fill v u) z=t := by rw [compose,f,e]
                    rw [(factor ..).2 h] at a; contradiction

end TreeDiv
