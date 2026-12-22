/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Counting recoverable original inputs, not just invertible image labels -/

@[expose] public section
namespace LabelRecovery

/-- **Inputs successfully recovered from an output-indexed list of guesses.**
The decoder is credited only when the particular input that generated its output appears
among its guesses. Merely returning another point with the same image does not count.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §10.1, Definition 10.1 and discussion, pp. 188–190,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This distinguishes original-input
recovery from the book's any-preimage convention. -/
def hits {X Y : Type*} [DecidableEq X] (h : X → Y) (D : Finset X) (g : Y → Finset X) :=
  D.filter (fun x => x ∈ g (h x))

/-- **The exact list-recovery optimum is a sum of independently capped fiber sizes.**
For a fixed finite input set, a finite output type, and budget $k$ distinct guesses per
output, each fiber contributes at most its size or $k$, whichever is smaller. A single
choice of guess lists attains all these caps simultaneously. At budget one a representative
of every attained output always solves the any-preimage task, even when most original
inputs are not recoverable. These counts have no running-time requirement on a decoder.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §10.1, Definition 10.1 and discussion, pp. 188–190,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines inversion using any
preimage of the supplied function value. The separate original-input list budget and its tight
count are proved here. -/
theorem optimum {X Y : Type*} [DecidableEq X] [DecidableEq Y] [Fintype Y] (h : X → Y)
    (D : Finset X) (k : Nat) :
    let fib := fun y => D.filter (fun x => h x=y)
    let cap := ∑ y, min k (fib y).card
    (∀ g, (∀ y, (g y : Finset X).card ≤ k) → (hits h D g).card ≤ cap) ∧
    (∃ g, (∀ y, (g y : Finset X).card ≤ k) ∧ (hits h D g).card=cap) ∧
    ∃ pick : Y → Option X, ∀ y ∈ D.image h, ∃ x ∈ D, pick y=some x ∧ h x=y := by
  classical
  intro fib cap
  have sum (g : Y → Finset X) : (hits h D g).card=∑ y, (fib y ∩ g y).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f:=h) (t:=Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro y _; congr 1; ext x
    simp [hits,fib]; grind
  have best (y : Y) : ∃ t ⊆ fib y, t.card=min k (fib y).card :=
    Finset.exists_subset_card_eq (min_le_right ..)
  choose g sub size using best
  refine ⟨?_,⟨g,fun y => (size y).trans_le (min_le_left ..),?_⟩,?_⟩
  · intro f le; rw [sum]; apply Finset.sum_le_sum; intro y _
    exact le_min ((Finset.card_le_card Finset.inter_subset_right).trans (le y))
      (Finset.card_le_card Finset.inter_subset_left)
  · rw [sum]; apply Finset.sum_congr rfl; intro y _; rw [Finset.inter_eq_right.mpr (sub y),size]
  · let pick (y : Y) := if h : (fib y).Nonempty then some h.choose else none
    refine ⟨pick,?_⟩; intro y hy; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have n : (fib (h x)).Nonempty := ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
    have r := Finset.mem_filter.mp n.choose_spec
    exact ⟨_,r.1,by simp [pick,n],r.2⟩

end LabelRecovery
