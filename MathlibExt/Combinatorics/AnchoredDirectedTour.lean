/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Fixing the starting point in a directed tour certificate -/

@[expose] public section
namespace AnchoredTour

/-- **Rotate a cyclic listing of all cities without changing its direction.**
A cyclic listing is a bijection from residues modulo $n$ to cities. Shift
all positions by the same offset $k$. In particular position zero then names the city
formerly at $k$. No reversal of the sequence is involved.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.1, Example 2.2, p. 40, <https://theory.cs.princeton.edu/complexity/book.pdf>. This
acts on the sequence certificates given in the example. -/
def shift {V : Type*} {n : Nat} (t : ZMod n ≃ V) (k : ZMod n) : ZMod n ≃ V :=
  (Equiv.addRight k).trans t

/-- **Total directed cost with the closing edge included.**
Sum the cost of traveling from position $i$ to $i+1$ over all cyclic positions. Edge costs
may be asymmetric; natural costs suffice here. A single-city tour includes its self edge.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.1, Example 2.2, p. 40, <https://theory.cs.princeton.edu/complexity/book.pdf>. This
instantiates the length of the closed tour certificate. -/
def cost {V : Type*} {n : Nat} [NeZero n] (d : V → V → Nat) (t : ZMod n ≃ V) : Nat :=
  ∑ i : ZMod n, d (t i) (t (i+1))

private theorem same {V : Type*} {n : Nat} [NeZero n] (d : V → V → Nat) (t : ZMod n ≃ V)
    (k : ZMod n) : cost d (shift t k) = cost d t := by
  unfold cost
  simpa [shift,add_assoc,add_comm,add_left_comm] using
    (Equiv.sum_comp (Equiv.addRight k) (fun i : ZMod n => d (t i) (t (i+1))))

/-- **The rotation class of a tour has exactly one representative at any chosen anchor.**
For a nonempty cyclic listing, all rotations are distinct, have the same directed cost,
and precisely one places the anchor city at position zero. Thus there are $n$ raw rotations
of this certificate but one anchored choice, including at $n=1$. Arbitrary changes of
orientation or Hamiltonian-cycle multiplicities across different rotation classes are not counted.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.1, Example 2.2, p. 40, <https://theory.cs.princeton.edu/complexity/book.pdf>. This
canonical representative and the multiplicity statement are proved here. -/
theorem canonical {V : Type*} {n : Nat} [NeZero n] (d : V → V → Nat) (t : ZMod n ≃ V) (anchor : V) :
    (∀ k, cost d (shift t k) = cost d t) ∧ Function.Injective (shift t) ∧
    (∃! k : ZMod n, shift t k 0 = anchor) ∧ Nat.card (Set.range (shift t)) = n := by
  classical
  have eval0 (k : ZMod n) : shift t k 0 = t k := by simp [shift]
  have inj : Function.Injective (shift t) := by
    intro k l e; apply t.injective; rw [←eval0 k,←eval0 l,e]
  refine ⟨same d t,inj,⟨t.symm anchor,by simp [eval0],?_⟩,?_⟩
  · intro k eq; apply t.injective; simpa [eval0] using eq
  · have e := Equiv.ofInjective (shift t) inj
    simpa using (Nat.card_congr e).symm

end AnchoredTour
