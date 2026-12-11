/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GeneDuplicationSpeciesTreeDefs

namespace MetaMathlibExt.Complexity.NPComplete.GeneDuplicationSpeciesTree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GeneDuplicationSpeciesTreeInstance) :
    geneDuplicationSpeciesTreeDec (bitEncode i) = true ↔
      WellFormed i ∧ GeneDuplicationSpeciesTreeFeasible i := by
  simp [geneDuplicationSpeciesTreeDec, bitDecode_bitEncode]

/-- The gene tree with one leaf, of species `0`. -/
private abbrev leaf : GeneTree := ([0], [[0]])

/-- The gene tree with two leaves, both of species `0`, joined at the root `{0, 1}`. -/
private abbrev twin : GeneTree := ([0, 0], [[0, 1], [0], [1]])

/-- The clusters of a gene tree are its listed leaf sets. -/
example : geneClusters twin = {{0, 1}, {0}, {1}} := by decide

/-- The species of a cluster are the species of its leaves. -/
example : species twin {0, 1} = {0} := by decide

/-- The one-species tree. -/
private theorem one_hierarchy : IsBinaryHierarchy (Finset.range 1) {{0}} := by
  unfold IsBinaryHierarchy; decide

/-- A single leaf has no duplication, whatever the species tree. -/
private theorem leaf_duplications (S : Finset (Finset ℕ)) : duplications S leaf = 0 := by
  classical
  unfold duplications
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro C hC hdup
  obtain ⟨D, hD, hDC, -⟩ := hdup
  have hC' : C = {0} := by simpa [geneClusters] using hC
  have hD' : D = {0} := by simpa [geneClusters] using hD
  subst hC' hD'
  exact hDC.ne rfl

/-- One species and one leaf: the one-species tree has no duplication, so `K = 0` is met.
Accepted. -/
example :
    geneDuplicationSpeciesTreeDec (bitEncode ((1, [leaf],
        0) : GeneDuplicationSpeciesTreeInstance)) = true := by
  have hw : WellFormed ((1, [leaf], 0) : GeneDuplicationSpeciesTreeInstance) := by
    refine ⟨by decide, by decide, ?_⟩
    simp only [List.mem_singleton, forall_eq]
    exact ⟨by decide, by decide, by unfold IsBinaryHierarchy; decide⟩
  have hf : GeneDuplicationSpeciesTreeFeasible ((1, [leaf],
      0) : GeneDuplicationSpeciesTreeInstance) :=
    ⟨{{0}}, one_hierarchy, by simp [leaf_duplications]⟩
  simp [geneDuplicationSpeciesTreeDec, bitDecode_bitEncode, hw, hf]

/-- The root of `twin` is a duplication for every species tree: its child `{0}` has the same
species `{0}` as the root itself. -/
private theorem twin_duplication (S : Finset (Finset ℕ)) : 1 ≤ duplications S twin := by
  classical
  unfold duplications
  refine Finset.one_le_card.mpr ⟨{0, 1}, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
  refine ⟨{0}, by decide, by decide, by decide, fun E _ h => ?_⟩
  rwa [show species twin {0, 1} = species twin {0} by decide]

/-- Two leaves of the same species force a duplication at their root, so the well-formed bound
`K = 0` is rejected. -/
example : WellFormed ((1, [twin], 0) : GeneDuplicationSpeciesTreeInstance) ∧
    geneDuplicationSpeciesTreeDec (bitEncode ((1, [twin],
        0) : GeneDuplicationSpeciesTreeInstance)) = false := by
  have hw : WellFormed ((1, [twin], 0) : GeneDuplicationSpeciesTreeInstance) := by
    refine ⟨by decide, by decide, ?_⟩
    simp only [List.mem_singleton, forall_eq]
    exact ⟨by decide, by decide, by unfold IsBinaryHierarchy; decide⟩
  have h : ¬ GeneDuplicationSpeciesTreeFeasible ((1, [twin],
      0) : GeneDuplicationSpeciesTreeInstance) := by
    rintro ⟨S, -, hS⟩
    have := twin_duplication S
    simp at hS
    omega
  exact ⟨hw, by simp [geneDuplicationSpeciesTreeDec, bitDecode_bitEncode, h]⟩

/-- With the bound `K = 1` the duplication at the root of `twin` is allowed: accepted. -/
example :
    GeneDuplicationSpeciesTreeFeasible ((1, [twin], 1) : GeneDuplicationSpeciesTreeInstance) := by
  refine ⟨{{0}}, one_hierarchy, ?_⟩
  classical
  have hle : duplications {{0}} twin ≤ 1 := by
    unfold duplications
    refine (Finset.card_le_card fun C hC => ?_).trans (Finset.card_singleton ({0, 1} : Finset ℕ)).le
    obtain ⟨hC, D, hD, hDC, -⟩ := Finset.mem_filter.mp hC
    have hC' : C = {0, 1} ∨ C = {0} ∨ C = {1} := by simpa [geneClusters] using hC
    have hD' : D = {0, 1} ∨ D = {0} ∨ D = {1} := by simpa [geneClusters] using hD
    rcases hC' with rfl | rfl | rfl
    · simp
    · rcases hD' with rfl | rfl | rfl <;> exact absurd hDC (by decide)
    · rcases hD' with rfl | rfl | rfl <;> exact absurd hDC (by decide)
  simpa using hle

/-- Gene clusters must form a binary hierarchy: without its root `{0, 1}`, the two leaves give
no duplication, but the instance is malformed. -/
example :
    GeneDuplicationSpeciesTreeFeasible ((1, [([0, 0], [[0], [1]])],
        0) : GeneDuplicationSpeciesTreeInstance) ∧
    ¬ WellFormed ((1, [([0, 0], [[0], [1]])], 0) : GeneDuplicationSpeciesTreeInstance) := by
  refine ⟨⟨{{0}}, one_hierarchy, ?_⟩, ?_⟩
  · classical
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Nat.le_zero, duplications, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro C hC ⟨D, hD, hDC, -⟩
    have hC' : C = {0} ∨ C = {1} := by simpa [geneClusters] using hC
    have hD' : D = {0} ∨ D = {1} := by simpa [geneClusters] using hD
    rcases hC' with rfl | rfl <;> rcases hD' with rfl | rfl <;> exact absurd hDC (by decide)
  · rintro ⟨-, -, h⟩
    exact absurd (h _ (List.mem_singleton_self _)).2.2.1 (by decide)

/-- Every species must occur in some gene tree: with two species and only species `0` present,
the instance is malformed. -/
example : ¬ WellFormed ((2, [leaf], 0) : GeneDuplicationSpeciesTreeInstance) := by
  rintro ⟨-, h, -⟩
  obtain ⟨G, hG, h1⟩ := h 1 (by decide)
  simp only [List.mem_singleton] at hG
  subst hG
  simp at h1

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : geneDuplicationSpeciesTreeDec [true] = false := by
  have h : bitDecode (α := GeneDuplicationSpeciesTreeInstance) [true] = none := rfl
  simp [geneDuplicationSpeciesTreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.GeneDuplicationSpeciesTree
