/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognitionDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open UnitLengthTreeGridEmbedding (UnitLengthTreeGridEmbeddingInstance Graph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : UnitLengthTreeGridEmbeddingInstance) :
    partialThreeDimensionalGridRecognitionDec (bitEncode i) = true ↔
      PartialGridRecognition.WellFormed i ∧ PartialThreeDimensionalGridFeasible i := by
  simp [partialThreeDimensionalGridRecognitionDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : UnitLengthTreeGridEmbeddingInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- Adjacent sites of the lattice have coordinate sums of different parity. -/
private theorem parity_of_adj (x y : StatMech.Lattice.Site 3)
    (h : (StatMech.Lattice.hypercubicLattice 3).Adj x y) :
    (x 0 + x 1 + x 2) % 2 ≠ (y 0 + y 1 + y 2) % 2 := by
  rw [StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_three] at h
  omega

/-- The triangle `0 - 1 - 2 - 0`. -/
private abbrev tri : UnitLengthTreeGridEmbeddingInstance := (3, [(0, 1), (1, 2), (0, 2)])

/-- The lattice is bipartite, so its pairwise adjacent sites would need three parities: the
triangle is not a subgraph. -/
private theorem tri_not_feasible : ¬ PartialThreeDimensionalGridFeasible tri := by
  rintro ⟨f⟩
  have e : ∀ a b : Fin 3, a ≠ b → (Graph tri).Adj a b := fun a b h => by
    rw [graph_adj]
    fin_cases a <;> fin_cases b <;> simp_all
  have a01 := parity_of_adj _ _ (f.toHom.map_adj (e 0 1 (by decide)))
  have a12 := parity_of_adj _ _ (f.toHom.map_adj (e 1 2 (by decide)))
  have a02 := parity_of_adj _ _ (f.toHom.map_adj (e 0 2 (by decide)))
  omega

/-- The star with centre `0` and five leaves `1, …, 5`. -/
private abbrev star5 : UnitLengthTreeGridEmbeddingInstance :=
  (6, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)])

/-- The centre goes to the origin and the leaves to five of its six lattice neighbours; the square
grid has only four, so this needs the third dimension. -/
private theorem star5_feasible : PartialThreeDimensionalGridFeasible star5 := by
  let f : Fin 6 → StatMech.Lattice.Site 3 :=
    ![![0, 0, 0], ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1]]
  have hadj : ∀ a b : Fin 6, (a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ star5.2 ∨ ((b : ℕ),
      (a : ℕ)) ∈ star5.2)) →
      (f a 0 - f b 0).natAbs + (f a 1 - f b 1).natAbs + (f a 2 - f b 2).natAbs = 1 := by
    decide
  have hinj : ∀ a b : Fin 6, f a 0 = f b 0 → f a 1 = f b 1 → f a 2 = f b 2 → a = b := by
    decide
  refine ⟨⟨⟨f, fun {a b} h => ?_⟩, fun a b h => ?_⟩⟩
  · rw [graph_adj] at h
    rw [StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_three]
    exact hadj a b h
  · exact hinj a b (congrFun h 0) (congrFun h 1) (congrFun h 2)

/-- The star with five leaves is a simple graph and a subgraph of `ℤ³`: accepted. -/
example : partialThreeDimensionalGridRecognitionDec (bitEncode star5) = true := by
  have hw : PartialGridRecognition.WellFormed star5 := by
    unfold PartialGridRecognition.WellFormed; decide
  simp [partialThreeDimensionalGridRecognitionDec, bitDecode_bitEncode, hw, star5_feasible]

/-- The triangle is a well-formed graph but not a subgraph of `ℤ³`: rejected. -/
example : PartialGridRecognition.WellFormed tri ∧
    partialThreeDimensionalGridRecognitionDec (bitEncode tri) = false :=
  ⟨by unfold PartialGridRecognition.WellFormed; decide,
    by simp [partialThreeDimensionalGridRecognitionDec, bitDecode_bitEncode, tri_not_feasible]⟩

/-- An edge listed in both directions is malformed. -/
example : ¬ PartialGridRecognition.WellFormed
    ((2, [(0, 1), (1, 0)]) : UnitLengthTreeGridEmbeddingInstance) := by
  unfold PartialGridRecognition.WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : partialThreeDimensionalGridRecognitionDec [true] = false := by
  have h : bitDecode (α := UnitLengthTreeGridEmbeddingInstance) [true] = none := rfl
  simp [partialThreeDimensionalGridRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognition
