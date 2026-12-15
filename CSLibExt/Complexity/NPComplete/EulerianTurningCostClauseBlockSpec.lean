/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostClauseBlockLoop
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostOccurrenceStreamSpec
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingListSpec
import Mathlib.Tactic.FinCases

/-!
# Identifying the clause blocks with the numbered graph

Each prepared clause has exactly three corners. Its six stored endpoint fields are the graph's
incoming and outgoing ports in corner order. Printing the three selected pairs gives the
canonical clause section of the graph edge list, between the ring and network sections.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.OrderedEnumeration
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Machine

variable {n : ℕ} (φ : TriangleFormula n)

/-- All six ordered labels of one clause, with side zero before side one at each corner. -/
def clauseNumberedFields (c : Fin φ.length) (i : Fin 6) : ℕ :=
  let j : Fin 3 := ⟨i.val / 2, by have := i.isLt; omega⟩
  let d : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
  (φ.reductionVertices.numbering (.inl (φ.cornerPort (c, j) d))).val

/-- The sequence of all six-count records. -/
def clauseNumberedBlocks : List (Fin 6 → ℕ) := (List.finRange φ.length).map φ.clauseNumberedFields

/-- The record labels lie in the graph's finite vertex range. -/
theorem clauseNumberedFields_lt (c : Fin φ.length) (i : Fin 6) :
    φ.clauseNumberedFields c i < φ.reductionVertices.entries.length := by
  unfold clauseNumberedFields
  exact Fin.isLt _

/-- A single record has exactly the three consecutive incoming/outgoing payload pairs. -/
theorem clauseNumberedFields_word (c : Fin φ.length) :
    (clauseInputPayloads (φ.clauseNumberedFields c)).flatMap delimit =
      (List.finRange 3).flatMap (fun j => φ.numberedCornerWord (c, j)) := by
  let e (j : Fin 3) (d : Fin 2) := delimit
    (cnt true (φ.reductionVertices.numbering (.inl (φ.cornerPort (c, j) d))).val)
  change e 0 0 ++ (e 0 1 ++ (e 1 0 ++ (e 1 1 ++ (e 2 0 ++ (e 2 1 ++ []))))) =
    (e 0 0 ++ e 0 1) ++ ((e 1 0 ++ e 1 1) ++ ((e 2 0 ++ e 2 1) ++ []))
  simp only [List.append_nil, List.append_assoc]

/-- The literal traversal's entire ordered word is the exact sequence of six-label blocks. -/
theorem numberedCornerWord_eq_clauseBlocksWord :
    (φ.corners.map φ.numberedCornerWord).flatten = clauseBlocksWord φ.clauseNumberedBlocks := by
  change ((List.finRange φ.length).flatMap (fun c =>
    (List.finRange 3).map (fun j => (c, j)))).flatMap φ.numberedCornerWord = _
  unfold clauseBlocksWord clauseNumberedBlocks
  rw [List.flatMap_assoc, List.flatMap_map, List.flatMap_assoc]
  apply List.flatMap_congr
  intro c _
  rw [List.flatMap_map]
  exact (φ.clauseNumberedFields_word c).symm

/-- The three rows of a six-label record are the original clause connection endpoints. -/
theorem clauseEdgeRows_numberedFields (c : Fin φ.length) :
    clauseEdgeRows (φ.clauseNumberedFields c) =
      (List.finRange 3).map (fun i => φ.printedEdge (.inr (.inl (c, i)))) := by
  unfold clauseEdgeRows
  apply List.map_congr_left
  intro i _
  fin_cases i <;> simp [clauseNumberedFields, outgoingField, nextIncomingField, printedEdge,
    orderedEnds, junctionRingNext]

/-- The resulting clause-edge rows agree with the canonical edge list's clause subblock. -/
theorem clauseBlocksRows_numbered_eq : clauseBlocksRows φ.clauseNumberedBlocks =
    φ.corners.map (fun p => φ.printedEdge (.inr (.inl p))) := by
  change ((List.finRange φ.length).map φ.clauseNumberedFields).flatMap clauseEdgeRows =
    (((List.finRange φ.length).flatMap (fun c => (List.finRange 3).map (fun i => (c, i)))).map
      (fun p => φ.printedEdge (.inr (.inl p))))
  rw [List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro c _
  rw [List.map_map]
  exact φ.clauseEdgeRows_numberedFields c

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
