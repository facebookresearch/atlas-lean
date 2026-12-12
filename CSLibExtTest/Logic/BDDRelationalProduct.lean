/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.BDDRelationalProduct

/-!
# Tests for relational product correctness

`CSLibExtTest.Logic.BDDRelationalProduct.edge` requires variables zero and one;
`CSLibExtTest.Logic.BDDRelationalProduct.accepting` requires variables one and two.
`CSLibExtTest.Logic.BDDRelationalProduct.preimage` abstracts variables one and two.
The input dependency certificates are
`CSLibExtTest.Logic.BDDRelationalProduct.edge_dep` and
`CSLibExtTest.Logic.BDDRelationalProduct.accepting_dep`.
`CSLibExtTest.Logic.BDDRelationalProduct.preimage_eval` derives the projected truth table
from the specification. Examples check both truth values, kept-variable dependence,
uniqueness, incompatible operands, repeated abstraction, and empty abstraction.
-/

namespace CSLibExtTest.Logic.BDDRelationalProduct

open Cslib.Logic.LegacyPL Cslib.Logic.LegacyPL.BDD
open MathlibExt.Logic.BDDRelationalProductWanted

private def edge : BDD := node 0 (leaf false) (node 1 (leaf false) (leaf true))

private def accepting : BDD := node 1 (leaf false) (node 2 (leaf false) (leaf true))

private def preimage : BDD := [1, 2].foldr existsVar (apply (· && ·) edge accepting)

private theorem edge_dep :
    DependsOn edge.eval {i | i ∈ ([0] : List Nat) ∨ i ∈ ([1, 2] : List Nat)} := by
  intro σ τ h
  simp only [edge, eval_node, eval_leaf]
  rw [h 0 (by simp), h 1 (by simp)]

private theorem accepting_dep :
    DependsOn accepting.eval {i | i ∈ ([1, 2] : List Nat)} := by
  intro σ τ h
  simp only [accepting, eval_node, eval_leaf]
  rw [h 1 (by simp), h 2 (by simp)]

private theorem preimage_eval (σ : Nat → Bool) : preimage.eval σ = σ 0 := by
  have h := relational_product_spec [0] [1, 2] (by simp) edge accepting
    (by simp [edge, OrderedFrom]) (by simp [accepting, OrderedFrom]) edge_dep accepting_dep
  apply Bool.eq_iff_iff.mpr
  dsimp only [preimage]
  rw [h.1 σ]
  constructor
  · rintro ⟨ρ, hρ, hf, _⟩
    have h₀ : ρ 0 = true := by
      by_cases h₀ : ρ 0 = true
      · exact h₀
      · simp [edge, eval, h₀] at hf
    exact (hρ 0 (by simp)).symm.trans h₀
  · intro h₀
    refine ⟨fun _ ↦ true, ?_, rfl, rfl⟩
    intro i hi
    have hi₀ : i = 0 := by simpa using hi
    subst i
    exact h₀.symm

example : preimage.eval (fun i ↦ i == 0) = true ∧
    preimage.eval (fun i ↦ i == 3) = false := by
  simp [preimage_eval]

example (σ τ : Nat → Bool) (h₀ : σ 0 = τ 0) : preimage.eval σ = preimage.eval τ := by
  have h := relational_product_spec [0] [1, 2] (by simp) edge accepting
    (by simp [edge, OrderedFrom]) (by simp [accepting, OrderedFrom]) edge_dep accepting_dep
  apply h.2.1
  intro i hi
  have hi₀ : i = 0 := by simpa using hi
  subst i
  exact h₀

example : preimage = node 0 (leaf false) (leaf true) := by
  have h := relational_product_spec [0] [1, 2] (by simp) edge accepting
    (by simp [edge, OrderedFrom]) (by simp [accepting, OrderedFrom]) edge_dep accepting_dep
  have hr := h.2.2 (by simp [edge, IsROBDD, OrderedFrom, Reduced])
    (by simp [accepting, IsROBDD, OrderedFrom, Reduced])
  apply Eq.symm
  apply hr.2 _ (by simp [IsROBDD, OrderedFrom, Reduced])
  intro σ
  change (node 0 (leaf false) (leaf true)).eval σ = preimage.eval σ
  rw [preimage_eval]
  cases h₀ : σ 0 <;> simp [h₀]

example (σ : Nat → Bool) :
    ([1, 2].foldr existsVar
      (apply (· && ·) edge (node 1 (leaf true) (leaf false)))).eval σ = false := by
  have hg : DependsOn (node 1 (leaf true) (leaf false)).eval
      {i | i ∈ ([1, 2] : List Nat)} := by
    intro ρ τ h
    simp only [eval_node, eval_leaf]
    rw [h 1 (by simp)]
  have h := relational_product_spec [0] [1, 2] (by simp) edge
    (node 1 (leaf true) (leaf false)) (by simp [edge, OrderedFrom])
    (by simp [OrderedFrom]) edge_dep hg
  rw [← Bool.not_eq_true]
  intro hr
  obtain ⟨ρ, _, hf, hg⟩ := (h.1 σ).mp hr
  cases hp : ρ 1 <;> simp [edge, eval, hp] at hf hg

example (σ : Nat → Bool) :
    ([1, 2, 1].foldr existsVar (apply (· && ·) edge accepting)).eval σ = preimage.eval σ := by
  have hf : DependsOn edge.eval
      {i | i ∈ ([0] : List Nat) ∨ i ∈ ([1, 2, 1] : List Nat)} :=
    edge_dep.mono (by intro i hi; simpa [or_assoc, or_left_comm, or_comm] using hi)
  have hg : DependsOn accepting.eval {i | i ∈ ([1, 2, 1] : List Nat)} :=
    accepting_dep.mono (by intro i hi; simpa [or_assoc, or_left_comm, or_comm] using hi)
  have h := relational_product_spec [0] [1, 2, 1] (by simp) edge accepting
    (by simp [edge, OrderedFrom]) (by simp [accepting, OrderedFrom]) hf hg
  have h' := relational_product_spec [0] [1, 2] (by simp) edge accepting
    (by simp [edge, OrderedFrom]) (by simp [accepting, OrderedFrom]) edge_dep accepting_dep
  exact Bool.eq_iff_iff.mpr ((h.1 σ).trans (h'.1 σ).symm)

example (σ : Nat → Bool) :
    (([] : List Nat).foldr existsVar (apply (· && ·) edge (leaf true))).eval σ = edge.eval σ := by
  have hf : DependsOn edge.eval {i | i ∈ ([0, 1] : List Nat) ∨ i ∈ ([] : List Nat)} := by
    intro ρ τ h
    simp only [edge, eval_node, eval_leaf]
    rw [h 0 (by simp), h 1 (by simp)]
  have hg : DependsOn (leaf true).eval {i | i ∈ ([] : List Nat)} := by
    intro ρ τ _
    rfl
  have h := relational_product_spec [0, 1] [] (by simp) edge (leaf true)
    (by simp [edge, OrderedFrom]) (by trivial) hf hg
  apply Bool.eq_iff_iff.mpr
  rw [h.1 σ]
  constructor
  · rintro ⟨ρ, hρ, he, _⟩
    have heq : edge.eval ρ = edge.eval σ := hf (by simpa using hρ)
    exact heq.symm.trans he
  · intro he
    exact ⟨σ, fun _ _ ↦ rfl, he, rfl⟩

end CSLibExtTest.Logic.BDDRelationalProduct
