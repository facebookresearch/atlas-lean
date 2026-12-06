/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.ForestAdjMatrixRank
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Rat.Init
import Mathlib.Algebra.Field.Rat

/-!
# Tests for the rank of the adjacency matrix of a forest

The path on three vertices has vertex cover number `1`, so its adjacency matrix has rank `2`
over `ℚ`. The triangle, which has a cycle, shows that acyclicity cannot be dropped: its
adjacency matrix has rank at most `3`, while twice its vertex cover number is `4`.
-/

open SimpleGraph

/-- The path on three vertices has vertex cover number `1`: the middle vertex meets both
edges, and some vertex is needed since the path has an edge. -/
theorem pathGraph_three_vertexCoverNum : (pathGraph 3).vertexCoverNum = 1 := by
  apply le_antisymm
  · have hcov : (pathGraph 3).IsVertexCover {1} := by
      intro a b hab
      rw [pathGraph_adj] at hab
      fin_cases a <;> fin_cases b <;> simp_all
    simpa using hcov.vertexCoverNum_le
  · rw [Order.one_le_iff_pos, pos_iff_ne_zero, Ne, vertexCoverNum_eq_zero]
    intro h
    have : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
    rw [h] at this
    exact this

/-- Non-vacuity: the path on three vertices is a forest with vertex cover number `1`, so its
adjacency matrix has rank `2` over `ℚ`. -/
example : ((pathGraph 3).adjMatrix ℚ).rank = 2 := by
  have h := (isAcyclic_pathGraph 3).rank_adjMatrix (K := ℚ)
  rw [pathGraph_three_vertexCoverNum] at h
  exact_mod_cast h

/-- Acyclicity cannot be dropped: for the triangle, the rank of the adjacency matrix over `ℚ` is
at most `3`, while twice the vertex cover number is `4`. -/
example : (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℚ).rank : ℕ∞) ≠
    2 * (⊤ : SimpleGraph (Fin 3)).vertexCoverNum := by
  have hcover : (⊤ : SimpleGraph (Fin 3)).vertexCoverNum = 2 := by
    rw [vertexCoverNum_top, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    rfl
  have hrank := Matrix.rank_le_card_width ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℚ)
  rw [Fintype.card_fin] at hrank
  rw [hcover]
  intro h
  have : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℚ).rank = 4 := by exact_mod_cast h
  omega
