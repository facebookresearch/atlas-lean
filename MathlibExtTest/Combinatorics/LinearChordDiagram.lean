/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearChordDiagram
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the genus of linear chord diagrams

A `2`-crossing has an intersection graph with one edge, which is acyclic, so its genus equals
its vertex cover number `1`. A `3`-crossing has the triangle as intersection graph: the rank of
its adjacency matrix over `ℤ/2` is `2`, so its genus is `1 = ⌊3/2⌋`, while its vertex cover number
is `2`. So the acyclicity hypothesis of `LinearChordDiagram.genus_eq_vertexCoverNum_of_isAcyclic`
cannot be dropped.
-/

open MathlibExt.Combinatorics.RandomChordCrossings

namespace LinearChordDiagram

/-- The `2`-crossing with chords `(0, 2)` and `(1, 3)`. -/
def twoCrossing : LinearChordDiagram where
  chords := {(0, 2), (1, 3)}
  fst_lt_snd := by decide
  endpoints_ne := by decide

/-- The `3`-crossing with chords `(0, 3)`, `(1, 4)` and `(2, 5)`. -/
def threeCrossing : LinearChordDiagram where
  chords := {(0, 3), (1, 4), (2, 5)}
  fst_lt_snd := by decide
  endpoints_ne := by decide

/-- The two chords of the `2`-crossing cross, so its intersection graph is complete. -/
theorem crossingGraph_twoCrossing : crossingGraph twoCrossing.chord = ⊤ := by
  ext c d
  simp only [SimpleGraph.top_adj]
  revert c d
  decide

/-- The three chords of the `3`-crossing cross pairwise, so its intersection graph is the
triangle. -/
theorem crossingGraph_threeCrossing : crossingGraph threeCrossing.chord = ⊤ := by
  ext c d
  simp only [SimpleGraph.top_adj]
  revert c d
  decide

/-- Non-vacuity: the intersection graph of the `2`-crossing has two vertices, so it is acyclic,
and the theorem gives genus `1`, its vertex cover number. -/
example : twoCrossing.genus = 1 := by
  have hcard : Fintype.card twoCrossing.chords = 2 := rfl
  have hacyc : (crossingGraph twoCrossing.chord).IsAcyclic := by
    apply SimpleGraph.IsAcyclic.of_card_le_two
    rw [ENat.card_eq_coe_fintype_card, hcard]
    rfl
  have h := genus_eq_vertexCoverNum_of_isAcyclic twoCrossing hacyc
  rw [crossingGraph_twoCrossing, SimpleGraph.vertexCoverNum_top, ENat.card_eq_coe_fintype_card,
    hcard] at h
  exact_mod_cast h

/-- The adjacency matrix of the triangle has rank `2` over `ℤ/2`: it is the product of a
`3 × 2` and a `2 × 3` matrix, and a `2 × 2` minor of it is invertible. -/
theorem rank_adjMatrix_top_fin_three :
    ((⊤ : SimpleGraph (Fin 3)).adjMatrix (ZMod 2)).rank = 2 := by
  have hA : (⊤ : SimpleGraph (Fin 3)).adjMatrix (ZMod 2) = !![0, 1, 1; 1, 0, 1; 1, 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hA]
  apply le_antisymm
  · have : (!![0, 1, 1; 1, 0, 1; 1, 1, 0] : Matrix (Fin 3) (Fin 3) (ZMod 2)) =
        (!![0, 1; 1, 0; 1, 1] : Matrix (Fin 3) (Fin 2) (ZMod 2)) *
          (!![1, 0, 1; 0, 1, 1] : Matrix (Fin 2) (Fin 3) (ZMod 2)) := by
      decide
    rw [this]
    exact (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_le_card_height _).trans (by simp))
  · have : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) =
        (!![0, 1, 0; 1, 0, 0] : Matrix (Fin 2) (Fin 3) (ZMod 2)) *
          (!![0, 1, 1; 1, 0, 1; 1, 1, 0] : Matrix (Fin 3) (Fin 3) (ZMod 2)) *
          (!![1, 0; 0, 1; 0, 0] : Matrix (Fin 3) (Fin 2) (ZMod 2)) := by
      decide
    calc 2 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).rank := by simp
      _ ≤ _ := by
          rw [this]
          exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Acyclicity cannot be dropped: the `3`-crossing has genus `1`, since the adjacency matrix of
its intersection graph, the triangle, has rank `2` over `ℤ/2`, while its vertex cover number is
`2`. -/
example : threeCrossing.genus = 1 ∧ (crossingGraph threeCrossing.chord).vertexCoverNum = 2 := by
  have hcard : Fintype.card threeCrossing.chords = 3 := rfl
  obtain ⟨e⟩ : Nonempty (threeCrossing.chords ≃ Fin 3) := ⟨Fintype.equivFinOfCardEq hcard⟩
  have hreindex : Matrix.reindex e e ((⊤ : SimpleGraph threeCrossing.chords).adjMatrix (ZMod 2)) =
      (⊤ : SimpleGraph (Fin 3)).adjMatrix (ZMod 2) := by
    ext i j
    simp [SimpleGraph.adjMatrix_apply]
  have hadj : (crossingGraph threeCrossing.chord).adjMatrix (ZMod 2) =
      (⊤ : SimpleGraph threeCrossing.chords).adjMatrix (ZMod 2) := by
    ext i j
    rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    simp only [crossingGraph_threeCrossing]
  refine ⟨?_, ?_⟩
  · unfold genus
    rw [hadj, ← Matrix.rank_reindex e e, hreindex, rank_adjMatrix_top_fin_three]
  · rw [crossingGraph_threeCrossing, SimpleGraph.vertexCoverNum_top,
      ENat.card_eq_coe_fintype_card, hcard]
    rfl

end LinearChordDiagram
