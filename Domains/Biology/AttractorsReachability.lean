/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Finite.Defs

/-!
# Attractors via forward and backward reachability

Defines forward and backward reachability, attractors, and transient states. In a finite
state transition graph, characterizes attractor membership by reachability, proves backward
propagation of transience, and identifies attractors and their transient exterior predecessors.
The proof uses reflexivity and transitivity of reachability.

Source: A. Garg, A. Di Cara, I. Xenarios, L. Mendoza, G. De Micheli,
"Synchronous versus asynchronous modeling of gene regulatory networks",
Bioinformatics 24(17) (2008), 1917–1925, Definitions 1–6 and Theorems 1–2,
https://doi.org/10.1093/bioinformatics/btn336.
-/

@[expose] public section

namespace WantedExt.Biology.AttractorsReachabilityWanted

/-- States reachable from `i` by zero or more transitions. -/
def forwardReachable {α : Type*} (r : α → α → Prop) (i : α) : Set α :=
  {j | Relation.ReflTransGen r i j}

/-- States from which `i` is reachable by zero or more transitions. -/
def backwardReachable {α : Type*} (r : α → α → Prop) (i : α) : Set α :=
  {j | Relation.ReflTransGen r j i}

/-- An attractor is a nonempty set equal to the forward-reachable set of each of its states. -/
def IsAttractor {α : Type*} (r : α → α → Prop) (A : Set α) : Prop :=
  A.Nonempty ∧ ∀ i ∈ A, forwardReachable r i = A

/-- A transient state belongs to no attractor. -/
def IsTransient {α : Type*} (r : α → α → Prop) (i : α) : Prop :=
  ¬ ∃ A : Set α, IsAttractor r A ∧ i ∈ A

/-- In a finite state transition graph, a state belongs to an attractor exactly when every
forward-reachable state can reach it back; otherwise it is transient. Every state that can
reach a transient state is transient. Each attractor containing `i` equals the forward-reachable
set of `i`, and every state that can reach `i` but is not reachable from `i` is transient.
Reachability includes paths of length zero, and attractors are required to be nonempty.

Source: A. Garg, A. Di Cara, I. Xenarios, L. Mendoza, G. De Micheli,
"Synchronous versus asynchronous modeling of gene regulatory networks",
Bioinformatics 24(17) (2008), 1917–1925, Definitions 1–6 and Theorems 1–2,
https://doi.org/10.1093/bioinformatics/btn336. -/
public theorem attractors_via_reachability (α : Type*) [Finite α]
    (r : α → α → Prop) (i : α) :
    ((∃ A : Set α, IsAttractor r A ∧ i ∈ A) ↔
      forwardReachable r i ⊆ backwardReachable r i) ∧
    (IsTransient r i → ∀ j ∈ backwardReachable r i, IsTransient r j) ∧
    (∀ A : Set α, IsAttractor r A → i ∈ A →
      A = forwardReachable r i ∧
        ∀ j ∈ backwardReachable r i \ forwardReachable r i, IsTransient r j)
    := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨A, hA, hi⟩ j hij
    have hj : j ∈ A := by
      rw [← hA.2 i hi]
      exact hij
    change i ∈ forwardReachable r j
    rw [hA.2 j hj]
    exact hi
  · intro h
    refine ⟨forwardReachable r i, ⟨⟨i, Relation.ReflTransGen.refl⟩, ?_⟩,
      Relation.ReflTransGen.refl⟩
    intro j hij
    apply Set.ext
    intro k
    constructor
    · intro hjk
      exact Relation.ReflTransGen.trans hij hjk
    · intro hik
      exact Relation.ReflTransGen.trans (h hij) hik
  · rintro hi j hji ⟨A, hA, hj⟩
    apply hi
    refine ⟨A, hA, ?_⟩
    rw [← hA.2 j hj]
    exact hji
  · intro A hA hi
    refine ⟨(hA.2 i hi).symm, ?_⟩
    rintro j ⟨hji, hij⟩ ⟨B, hB, hj⟩
    have hiB : i ∈ B := by
      rw [← hB.2 j hj]
      exact hji
    apply hij
    rw [hB.2 i hiB]
    exact hj

end WantedExt.Biology.AttractorsReachabilityWanted
