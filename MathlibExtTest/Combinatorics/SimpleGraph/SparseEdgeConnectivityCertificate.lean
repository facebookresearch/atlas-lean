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

private theorem parallelEdges_cut (H : Set (Fin 2)) :
    parallelEdges.cutEdges H {0} = H := by
  ext e
  change (e ∈ H ∧ ∃ u ∈ ({0} : Set (Fin 2)), ∃ v ∉ ({0} : Set (Fin 2)),
    parallelEdges.Inc u e ∧ parallelEdges.Inc v e) ↔ e ∈ H
  refine ⟨And.left, fun he ↦ ⟨he, 0, by simp, 1, by simp, ?_, ?_⟩⟩
  · exact Sym2.mem_mk_left 0 1
  · exact Sym2.mem_mk_right 0 1

-- Retaining all edges is a certificate, but dropping one parallel edge fails at threshold two.
example : parallelEdges.IsKEdgeConnectivityCertificate 2 Set.univ :=
  fun _ ↦ min_le_left _ _

example : ¬parallelEdges.IsKEdgeConnectivityCertificate 2 {0} := by
  intro h
  have hcut := h {0}
  simp [parallelEdges_cut, Nat.card_fin] at hcut

-- The graph obtained by forgetting multiplicity is acyclic, but the two-edge multigraph is not.
example : ¬parallelEdges.IsForest Set.univ := by
  intro h
  have he : (0 : Fin 2) = 1 := h.1 (Set.mem_univ 0) (Set.mem_univ 1) rfl
  exact (by decide : (0 : Fin 2) ≠ 1) he

-- The second forest cannot reuse an edge from the first forest.
example (F : ℕ → Set (Fin 2)) (h : parallelEdges.IsGreedyForestDecomposition F) :
    Disjoint (F 0) (F 1) := by
  rw [Set.disjoint_left]
  intro e he₀ he₁
  have hnot : e ∉ ⋃ j < (1 : ℕ), F j := (h 1).prop.1 he₁
  exact hnot (Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨Nat.zero_lt_succ 0, he₀⟩⟩)

end MathlibExtTest.SparseEdgeConnectivityCertificate
