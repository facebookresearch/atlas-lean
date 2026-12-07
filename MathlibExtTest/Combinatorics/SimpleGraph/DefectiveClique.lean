/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.DefectiveClique
import Mathlib.Data.Finset.Sym

/-! Tests for the common-neighbor criterion for defective cliques. -/

open SimpleGraph

namespace MathlibExtTest.Combinatorics.SimpleGraph.DefectiveClique

-- The fixture has edges 0–2 and 1–2, with vertex 3 isolated.
private def pathWithIsolatedVertex : SimpleGraph (Fin 4) :=
  fromRel fun x y ↦ x = 2 ∧ (y = 0 ∨ y = 1)

private instance : DecidableRel pathWithIsolatedVertex.Adj :=
  inferInstanceAs (DecidableRel (fromRel fun x y : Fin 4 ↦ x = 2 ∧ (y = 0 ∨ y = 1)).Adj)

private instance : DecidableRel pathWithIsolatedVertexᶜ.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ ¬ pathWithIsolatedVertex.Adj x y))

-- The three-vertex path has exactly one missing edge. Its endpoints share a neighbor.
private theorem pathHasCommonNeighbor :
    ∃ w ∈ ({0, 1, 2} : Finset (Fin 4)), w ∈ pathWithIsolatedVertex.commonNeighbors 0 1 := by
  let S : Finset (Fin 4) := {0, 1, 2}
  have hmissing : (pathWithIsolatedVertexᶜ.induce (S : Set (Fin 4))).edgeSet.ncard = 1 := by
    rw [Set.ncard_eq_toFinset_card']
    decide
  exact pathWithIsolatedVertex.exists_mem_commonNeighbors_of_ncard_edgeSet_compl_induce_le
    (S := S) (k := 1) hmissing.le (by decide) (by decide) (by decide) (by decide)

-- The two endpoints still miss only one edge, but the induced set excludes their common neighbor.
private theorem pathEndpointsBoundary :
    let S : Finset (Fin 4) := {0, 1}
    (pathWithIsolatedVertexᶜ.induce (S : Set (Fin 4))).edgeSet.ncard = 1 ∧
      S.card = 1 + 1 ∧
      pathWithIsolatedVertexᶜ.Adj 0 1 ∧
      ¬ ∃ w ∈ S, w ∈ pathWithIsolatedVertex.commonNeighbors 0 1 := by
  dsimp only
  refine ⟨?_, by decide, by decide, ?_⟩
  · rw [Set.ncard_eq_toFinset_card']
    decide
  · rintro ⟨w, hw, hcommon⟩
    have hw' : w = 0 ∨ w = 1 := by simpa using hw
    rcases hw' with rfl | rfl
    · exact pathWithIsolatedVertex.notMem_commonNeighbors_left 0 1 hcommon
    · exact pathWithIsolatedVertex.notMem_commonNeighbors_right 0 1 hcommon

end MathlibExtTest.Combinatorics.SimpleGraph.DefectiveClique
