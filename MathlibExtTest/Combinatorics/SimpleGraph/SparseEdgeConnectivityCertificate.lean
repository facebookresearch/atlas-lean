/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.SimpleGraph.SparseEdgeConnectivityCertificate

/-! # Regression tests for sparse edge-connectivity certificate definitions -/

namespace MathlibExtTest.SparseEdgeConnectivityCertificate

open SimpleGraph

private def parallelEdges : EdgeIndexedMultigraph (Fin 2) (Fin 2) where
  ends _ := s(0, 1)
  loopless := by
    intro _ v
    fin_cases v <;> decide

private theorem parallel_restrict_univ :
    parallelEdges.toGraph.restrict Set.univ = parallelEdges.toGraph :=
  Graph.restrict_self _

private theorem mem_parallel_cut (A : Set (Fin 2)) (S : Set (Fin 2)) (e : Fin 2) :
    e ∈ (parallelEdges.toGraph.restrict A).edgeCut S ↔
      e ∈ A ∧ ((0 ∈ S ∧ 1 ∉ S) ∨ (1 ∈ S ∧ 0 ∉ S)) := by
  rw [Graph.mem_edgeCut_iff]
  constructor
  · rintro ⟨u, v, he, hu, hv⟩
    have he' : e ∈ A ∧ s((0 : Fin 2), 1) = s(u, v) := by
      simpa only [Graph.restrict_isLink, EdgeIndexedMultigraph.toGraph, parallelEdges] using he
    rcases Sym2.eq_iff.mp he'.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨he'.1, Or.inl ⟨hu, hv⟩⟩
    · exact ⟨he'.1, Or.inr ⟨hu, hv⟩⟩
  · rintro ⟨he, h | h⟩
    · refine ⟨0, 1, ?_, h.1, h.2⟩
      rw [Graph.restrict_isLink]
      exact ⟨he, rfl⟩
    · refine ⟨1, 0, ?_, h.1, h.2⟩
      rw [Graph.restrict_isLink]
      exact ⟨he, Sym2.eq_swap⟩

private theorem parallel_cut_at_zero (A : Set (Fin 2)) :
    (parallelEdges.toGraph.restrict A).edgeCut {0} = A := by
  ext e
  simp [mem_parallel_cut]

-- The same one-edge spanning subgraph succeeds at threshold one but fails at threshold two.
example : parallelEdges.IsKEdgeConnectivityCertificate 1 {0} := by
  refine ⟨le_rfl, fun S ↦ ?_⟩
  by_cases h : (0 ∈ S ∧ 1 ∉ S) ∨ (1 ∈ S ∧ 0 ∉ S)
  · have hCut : (parallelEdges.toGraph.restrict {0}).edgeCut S = {0} := by
      ext e
      simp [mem_parallel_cut, h]
    rw [hCut, Set.ncard_singleton]
    exact min_le_right _ _
  · have hCut : parallelEdges.toGraph.edgeCut S = ∅ := by
      rw [← parallel_restrict_univ]
      ext e
      simp [mem_parallel_cut, h]
    simp [hCut]

example : ¬parallelEdges.IsKEdgeConnectivityCertificate 2 {0} := by
  intro h
  have hFull : parallelEdges.toGraph.edgeCut {0} = Set.univ := by
    simpa only [parallel_restrict_univ] using parallel_cut_at_zero Set.univ
  have hcut := h.2 {0}
  simp [hFull, parallel_cut_at_zero, Nat.card_fin] at hcut

-- The full edge set is a certificate at a positive threshold, but not at zero.
example : parallelEdges.IsKEdgeConnectivityCertificate 2 Set.univ := by
  refine ⟨by decide, fun S ↦ ?_⟩
  rw [parallel_restrict_univ]
  exact min_le_left _ _

example : ¬parallelEdges.IsKEdgeConnectivityCertificate 0 Set.univ :=
  fun h ↦ (by decide : ¬1 ≤ (0 : ℕ)) h.1

-- Forgetting multiplicity would incorrectly describe this two-edge cycle as a forest.
example : ¬parallelEdges.IsForest Set.univ := by
  intro h
  have he : (0 : Fin 2) = 1 := h.1 (Set.mem_univ 0) (Set.mem_univ 1) rfl
  exact (by decide : (0 : Fin 2) ≠ 1) he

private def triangle : EdgeIndexedMultigraph (Fin 3) ↥((⊤ : SimpleGraph (Fin 3)).edgeSet) where
  ends := Subtype.val
  loopless e v h :=
    (⊤ : SimpleGraph (Fin 3)).not_isDiag_of_mem_edgeSet e.2 (h.symm ▸ Sym2.diag_isDiag v)

private theorem triangle_ends_image :
    triangle.ends '' Set.univ = (⊤ : SimpleGraph (Fin 3)).edgeSet := by
  ext e
  constructor
  · rintro ⟨f, _, rfl⟩
    exact f.2
  · intro he
    exact ⟨⟨e, he⟩, Set.mem_univ _, rfl⟩

-- A triangle has no parallel pair, but it still fails the acyclicity condition.
example : Function.Injective triangle.ends := Subtype.val_injective

example : ¬triangle.IsForest Set.univ := by
  intro h
  have ht : (⊤ : SimpleGraph (Fin 3)).IsAcyclic := by
    simpa only [triangle_ends_image, SimpleGraph.fromEdgeSet_edgeSet] using h.2
  refine ht.cliqueFree_three Finset.univ ⟨?_, by simp⟩
  intro x _ y _ hxy
  exact (SimpleGraph.top_adj x y).mpr hxy

-- An empty first stage is disjoint from everything, but is not maximal here.
example (F : ℕ → Set (Fin 2)) (hzero : F 0 = ∅) :
    ¬parallelEdges.IsGreedyForestDecomposition F := by
  intro h
  have hForest : parallelEdges.IsForest {0} := by
    constructor
    · intro e he f hf _
      exact (Set.mem_singleton_iff.mp he).trans (Set.mem_singleton_iff.mp hf).symm
    · exact SimpleGraph.IsAcyclic.of_card_le_two (by
        simp [ENat.card_eq_coe_fintype_card])
  have hResidual : ({0} : Set (Fin 2)) ⊆ (⋃ j < (0 : ℕ), F j)ᶜ := by
    intro e _ he
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp he
    obtain ⟨hj0, _⟩ := Set.mem_iUnion.mp hj
    exact Nat.not_lt_zero j hj0
  have hsub : ({0} : Set (Fin 2)) ⊆ F 0 :=
    (maximal_subset_iff'.mp (h 0)).2 ⟨hResidual, hForest⟩ (by simp [hzero])
  have he : (0 : Fin 2) ∈ F 0 := hsub (by simp)
  simpa [hzero] using he

-- The second forest cannot reuse an edge from the first forest.
example (F : ℕ → Set (Fin 2)) (h : parallelEdges.IsGreedyForestDecomposition F) :
    Disjoint (F 0) (F 1) := by
  rw [Set.disjoint_left]
  intro e he₀ he₁
  have hnot : e ∉ ⋃ j < (1 : ℕ), F j := (h 1).prop.1 he₁
  exact hnot (Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨Nat.zero_lt_succ 0, he₀⟩⟩)

end MathlibExtTest.SparseEdgeConnectivityCertificate
