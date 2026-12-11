/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.PerfectTransferNetworks
import Mathlib.Tactic.NormNum

/-! A time-consistent binary tree with a universal character and a private character.
The same tree cannot obey a zero-root, single-mutation-per-position convention. -/

@[expose] public section

open Domains.Biology.Phylogenetics.PerfectTransfer Relation

private def cherry : Digraph (Fin 3) := ⟨fun x y ↦ x = 0 ∧ y ≠ 0⟩

private instance (x y : Fin 3) : Decidable (cherry.Adj x y) :=
  inferInstanceAs (Decidable (x = 0 ∧ y ≠ 0))

private theorem cherry_tree : cherry.IsRootedTree 0 := by
  apply Digraph.isRootedTree_iff.2
  refine ⟨fun _ h ↦ h.2 rfl, fun v hv ↦ ⟨0, ⟨rfl, hv⟩, fun _ h ↦ h.1⟩, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · subst v
    exact .refl
  · exact .single ⟨rfl, hv⟩

private def network : Network (Fin 3) where
  finite := inferInstance
  graph := cherry
  support := cherry
  root := 0
  support_le := le_rfl
  acyclic := cherry_tree.1
  tree := cherry_tree
  sameLeaves _ := Iff.rfl
  binary := by
    right
    simp only [Nat.card_eq_fintype_card]
    decide
  timeConsistent := by
    refine ⟨fun v ↦ if v = 0 then 1 else 0, fun x y h ↦ ?_, fun _ _ h hn ↦ (hn h).elim⟩
    simp [h.1, h.2]

private def labels (v : Fin 3) : Set Bool := {c | c = false ∨ v = 2}

private def dataSet (w : network.leaves) := labels w.val

private theorem explains_cherry : network.Explains dataSet labels := by
  refine ⟨fun _ ↦ rfl, fun _ _ h _ hc ↦ ?_, ?_⟩
  · rcases hc with h₁ | h₂
    · exact Or.inl h₁
    · have hf : (0 : Fin 3) = 2 := h.1.symm.trans h₂
      exact (by decide : (0 : Fin 3) ≠ 2) hf |>.elim
  · intro c
    cases c with
    | false =>
      let a : {v | false ∈ labels v} := ⟨0, Or.inl rfl⟩
      refine ⟨a, fun v ↦ ?_, fun b hb ↦ ?_⟩
      · by_cases hv : v.val = 0
        · exact (Subtype.ext hv : v = a) ▸ ReflTransGen.refl
        · exact .single ⟨rfl, hv⟩
      · rcases (hb a).cases_tail with he | ⟨_, -, e⟩
        · exact he.symm
        · exact (e.2 rfl).elim
    | true =>
      let a : {v | true ∈ labels v} := ⟨2, Or.inr rfl⟩
      have only (v : {v | true ∈ labels v}) : v = a :=
        Subtype.ext (v.property.resolve_left (by decide))
      exact ⟨a, fun v ↦ only v ▸ ReflTransGen.refl, fun b _ ↦ only b⟩

example : ∃ l, network.Explains dataSet l := ⟨labels, explains_cherry⟩

-- For a character present at both leaves, the root itself is the sole first appearance.
example : network.firstAppearances dataSet false = {0} := by
  have allAdmissible (v : Fin 3) : v ∈ network.admissible dataSet false := fun _ _ ↦ Or.inl rfl
  ext v
  constructor
  · rintro ⟨_, first⟩
    by_contra h
    exact first 0 (show cherry.Adj 0 v from ⟨rfl, h⟩) (allAdmissible 0)
  · rintro (rfl : v = 0)
    exact ⟨allAdmissible 0, fun _ e ↦ (e.2 rfl).elim⟩

-- Both edges are tree edges. The all-zero root forces two separate gains of `false`,
-- independently of any crossover budget. The leaf data are distinct: only leaf 2 has `true`.
example (f : Fin 3 → Set Bool) (zero : f 0 = ∅)
    (observed : ∀ w : network.leaves, f w.val = dataSet w) :
    ¬ ({e : Fin 3 × Fin 3 | cherry.Adj e.1 e.2 ∧ false ∉ f e.1 ∧ false ∈ f e.2} :
      Set (Fin 3 × Fin 3)).Subsingleton := by
  have gain (v : Fin 3) (hv : v ≠ 0) : false ∈ f v := by
    let w : network.leaves := ⟨v, fun _ e ↦ hv e.1⟩
    change false ∈ f w.val
    rw [observed w]
    exact Or.inl rfl
  have h0 : false ∉ f 0 := by simp [zero]
  intro hs
  have h : ((0, 1) : Fin 3 × Fin 3) = (0, 2) :=
    hs ⟨⟨rfl, by decide⟩, h0, gain 1 (by decide)⟩ ⟨⟨rfl, by decide⟩, h0, gain 2 (by decide)⟩
  exact (by decide : (1 : Fin 3) ≠ 2) (congrArg Prod.snd h)
