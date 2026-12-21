/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! # Canonical earliest stopping in a fixed-order decision trie -/

@[expose] public section
namespace PrefixPrune

/-- **A prefix trie queries the next unread bit at every branch and returns a Boolean at a leaf.**
Branches cannot skip an input coordinate. Leaves may stop at different depths.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision-tree model, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the fixed-coordinate-order
subclass of the source's decision trees. -/
inductive Trie where
  | leaf (b : Bool) | ask (l r : Trie)
  deriving DecidableEq, Repr

/-- **Read a trie on a bit stream and return its verdict and number of queries.**
A finite tree reads only a finite prefix. A stream model permits direct comparison of
trees with different depths, without padding the shallower tree with dummy queries.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision-tree model, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This records the number of input
coordinates examined on the chosen path. -/
def run : Trie → (Nat → Bool) → Bool × Nat
  | .leaf b,_ => (b,0)
  | .ask l r,x => let z := (if x 0 then run r else run l) (fun n => x (n+1)); (z.1,z.2+1)

private def join : Trie → Trie → Trie
  | .leaf a,.leaf b => if a=b then .leaf a else .ask (.leaf a) (.leaf b)
  | l,r => .ask l r

/-- **Prune both children and remove a query when they return the same constant immediately.**
Matching nonconstant child tries cannot be skipped: they read a suffix starting at the
next coordinate, not the current one.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Definitions 11.1–11.2, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>, for the decision-tree model and its
cost. The pruning construction is defined here. -/
@[no_expose] def prune : Trie → Trie
  | .leaf b => .leaf b | .ask l r => join (prune l) (prune r)

/-- **Equivalent fixed-order tries have one normal form and it stops as early as possible.**
The equivalence is equality of verdicts on every stream, not equality of query counts.
Pruning is idempotent. For each individual stream the normal form uses at most the queries
of every other trie computing the same function in this fixed sequential order.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Definitions 11.1–11.2, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>, for the decision-tree model and its
cost. Verdict preservation, idempotence, the single normal form per equivalence class and the
per-stream minimality of queries are proved here. -/
theorem normal (t : Trie) :
    (∀ x, (run (prune t) x).1=(run t x).1) ∧ prune (prune t)=prune t ∧
    ∀ u, (∀ x, (run t x).1=(run u x).1) ↔
      prune t=prune u ∧ ∀ x, (run (prune t) x).2≤(run u x).2 := by
  have fused (l r : Trie) (x : Nat → Bool) :
      (run (join l r) x).1=(run (.ask l r) x).1 ∧ (run (join l r) x).2≤(run (.ask l r) x).2 := by
    cases l <;> cases r <;> simp only [join] <;> try simp only [le_refl,and_self]
    split <;> cases e : x 0 <;> simp_all [run]
  have shrink (s : Trie) (x : Nat → Bool) : (run (prune s) x).1=(run s x).1 ∧
      (run (prune s) x).2≤(run s x).2 := by
    induction s generalizing x with
    | leaf => exact ⟨rfl,le_rfl⟩
    | ask l r il ir => have f := fused (prune l) (prune r) x; cases e : x 0 <;>
                         simp [run,e,prune] at f ⊢ <;> grind
  let push (b : Bool) (x : Nat → Bool) := fun n => match n with | 0 => b | i+1 => x i
  have const (s : Trie) (b : Bool) (h : ∀ x, (run s x).1=b) : prune s=.leaf b := by
    induction s with
    | leaf a => have e := h (fun _ => false); exact congrArg Trie.leaf e
    | ask l r il ir =>
      have le := il (fun x => h (push false x)); have re := ir (fun x => h (push true x))
      simp [prune,le,re,join]
  have canon (s u : Trie) (eq : ∀ x, (run s x).1=(run u x).1) : prune s=prune u := by
    induction s generalizing u with
    | leaf b => exact (const u b (fun x => (eq x).symm)).symm
    | ask l r il ir => cases u with
      | leaf b => exact const _ b eq
      | ask a b => exact congrArg₂ join (il a (fun x => eq (push false x)))
                     (ir b (fun x => eq (push true x)))
  refine ⟨fun x => (shrink t x).1,canon _ _ (fun x => (shrink t x).1),?_⟩
  intro u; constructor
  · intro eq; have same := canon t u eq; exact ⟨same,fun x => same ▸ (shrink u x).2⟩
  · rintro ⟨same,_⟩ x; rw [←(shrink t x).1,←(shrink u x).1,same]

end PrefixPrune
