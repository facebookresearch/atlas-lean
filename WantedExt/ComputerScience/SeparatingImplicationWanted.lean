/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finmap

@[expose] public section

universe u

namespace Cslib.Reynolds

/-- A heap is a finite partial map from admissible integer addresses to integer values. -/
abbrev Heap (Addr : Set ℤ) := Finmap (fun _ : Addr => ℤ)

/-- An assertion is a predicate on an integer-valued store and an admissible heap. -/
abbrev Assertion (Var : Type u) (Addr : Set ℤ) := (Var → ℤ) → Heap Addr → Prop

/-- Assertion operations on integer-valued stores and heaps over `Addr`. -/
structure AssertionOperations (Var : Type u) (Addr : Set ℤ) where
  emp : Assertion Var Addr
  pointsTo : ((Var → ℤ) → ℤ) → ((Var → ℤ) → ℤ) → Assertion Var Addr
  star : Assertion Var Addr → Assertion Var Addr → Assertion Var Addr
  wand : Assertion Var Addr → Assertion Var Addr → Assertion Var Addr
  valid : Assertion Var Addr → Prop

open Classical in
/-- **Separating implication and assertion semantics.** Construct the assertion
operations for integer-valued stores and finite heaps over a given set of
admissible addresses. Empty ownership means an empty heap; points-to holds when
the address expression denotes an admissible address and the heap is exactly the
singleton cell holding the value expression's denotation. Separating conjunction
splits the heap into disjoint parts at the same store. Separating implication
quantifies over every disjoint extension satisfying its antecedent at that store
and requires its consequent on the union. Validity means truth in every state.

Heap keys have subtype `Addr`, so every state heap, conjunction component, and
implication extension has its allocated domain contained in `Addr`. Finiteness
comes from `Finmap`; the address set need not be finite or nonempty. Stores are
`Var → ℤ`, and expressions are their integer-valued denotations on stores. Thus
points-to is false whenever its address expression evaluates outside `Addr`.
`Finmap.Disjoint` means disjoint allocated domains, and union is used only for
disjoint heaps.

Source: J. C. Reynolds, "Separation logic: a logic for shared mutable data structures",
Proceedings of the 17th Annual IEEE Symposium on Logic in Computer Science (LICS 2002),
Sections 2 and 3, <https://www.cs.cmu.edu/~jcr/seplogic.pdf>. -/
def_wanted separatingImplication (Var : Type u) (Addr : Set ℤ) :
    { ops : AssertionOperations Var Addr //
      (∀ (s : Var → ℤ) (h : Heap Addr), ops.emp s h ↔ h = ∅) ∧
      (∀ (e e' : (Var → ℤ) → ℤ) (s : Var → ℤ) (h : Heap Addr),
        ops.pointsTo e e' s h ↔
          ∃ a : Addr, (a : ℤ) = e s ∧ h = Finmap.singleton a (e' s)) ∧
      (∀ (p₀ p₁ : Assertion Var Addr) (s : Var → ℤ) (h : Heap Addr),
        ops.star p₀ p₁ s h ↔
          ∃ h₀ h₁ : Heap Addr, Finmap.Disjoint h₀ h₁ ∧
            h = h₀ ∪ h₁ ∧ p₀ s h₀ ∧ p₁ s h₁) ∧
      (∀ (p₀ p₁ : Assertion Var Addr) (s : Var → ℤ) (h : Heap Addr),
        ops.wand p₀ p₁ s h ↔
          ∀ h' : Heap Addr, Finmap.Disjoint h' h → p₀ s h' → p₁ s (h ∪ h')) ∧
      (∀ p : Assertion Var Addr,
        ops.valid p ↔ ∀ (s : Var → ℤ) (h : Heap Addr), p s h) }

end Cslib.Reynolds
