/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.UnitDistanceDimension
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Boundary cases for the first dimension-four edge count

The eight-edge and nine-edge bipartite examples differ by the sizes of *both* parts, not
simply by having many common neighbors. Nine edges are necessary, not sufficient.
-/

namespace MathlibExtTest.GraphTheory.UnitDistanceDimension

open SimpleGraph MathlibExt.GraphTheory.UnitDistanceDimensionFourEdgesErdosProblem1007Wanted

-- Two vertices can have four distinct common unit neighbors in space. This graph has eight edges.
example : HasUnitEmbedding (completeBipartiteGraph (Fin 2) (Fin 4)) 3 := by
  apply unitEmbedding_three_of_eight_edges
  change (completeBipartiteGraph (Fin 2) (Fin 4)).edgeSet.encard.toNat ≤ 8
  simp [encard_edgeSet_completeBipartiteGraph]

-- Three vertices cannot have three distinct common unit neighbors in three dimensions.
example : ¬ HasUnitEmbedding (completeBipartiteGraph (Fin 3) (Fin 3)) 3 := by
  intro h
  have le := Nat.sInf_le (s := {d | HasUnitEmbedding (completeBipartiteGraph (Fin 3) (Fin 3)) d}) h
  change graphDimension (completeBipartiteGraph (Fin 3) (Fin 3)) ≤ 3 at le
  rw [dimension_completeBipartite 3 3 le_rfl le_rfl] at le
  contradiction

-- The dimension remains exactly four when only one side grows.
example : graphDimension (completeBipartiteGraph (Fin 3) (Fin 17)) = 4 :=
  dimension_completeBipartite 3 17 le_rfl (by decide)

-- With one missing edge, even nine edges on five vertices still fit in space.
private def missingEdge : SimpleGraph (Fin 5) := (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(3, 4)}

example : missingEdge.edgeSet.ncard = 9 ∧ HasUnitEmbedding missingEdge 3 := by
  have edgeCount : missingEdge.edgeSet.ncard = 9 := by
    unfold missingEdge
    rw [edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem (by decide :
      s((3 : Fin 5), 4) ∈ (⊤ : SimpleGraph (Fin 5)).edgeSet),
      ← (⊤ : SimpleGraph (Fin 5)).coe_edgeFinset, Set.ncard_coe_finset,
      card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  refine ⟨edgeCount, unitEmbedding_three_of_small _ (by simp) (Or.inr ?_)⟩
  intro eq
  rw [eq, ← (⊤ : SimpleGraph (Fin 5)).coe_edgeFinset, Set.ncard_coe_finset,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at edgeCount
  contradiction

-- Forbidden sets need not consist only of the two centers. Avoid one extension when making
-- a second, even if the first point and either center already occur in the original set.
example (a b : EuclideanSpace ℝ (Fin 3)) (h : dist a b = 1)
    (T : Finset (EuclideanSpace ℝ (Fin 3))) :
    ∃ x ∉ T, ∃ y ∉ T, y ≠ x ∧ dist x a = 1 ∧ dist x b = 1 ∧ dist y a = 1 ∧ dist y b = 1 := by
  classical
  obtain ⟨x, hx, xa, xb⟩ := exists_fresh_unit_neighbor a b h T
  obtain ⟨y, hy, ya, yb⟩ := exists_fresh_unit_neighbor a b h (insert x T)
  have no : y ≠ x ∧ y ∉ T := by simpa using hy
  exact ⟨x, hx, y, no.2, no.1, xa, xb, ya, yb⟩

-- The induction includes arbitrary numbers of isolates, not just the nonempty support.
example (n : ℕ) : HasUnitEmbedding (⊥ : SimpleGraph (Fin n)) 3 := by
  apply unitEmbedding_three_of_eight_edges
  simp

-- Pulling back along a copy preserves each specified admissible dimension.
example {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (e : G ⊑ H) (h : HasUnitEmbedding H d) : HasUnitEmbedding G d :=
  e.elim fun f ↦ h.of_copy f

end MathlibExtTest.GraphTheory.UnitDistanceDimension
