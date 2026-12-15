/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostClauseConnections
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCompactNamesMachine
import Mathlib.Data.List.FinRange

/-!
# Recovering the ordered literal inventory of the graph input

The triangle presentation retains exactly the compact formula's order and signs. Listing the
corners in the graph's lexicographic order recovers the concatenation of the compact clauses.
This connects machine scans over raw name words to the graph's own occurrence lists.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation

open Cslib.Logic.LegacyPL

/-- Read the literals of a triangle in corner order, forgetting the index bounds. -/
def ClauseTriangle.toClause {n : ℕ} (t : ClauseTriangle n) : CNFClause :=
  List.ofFn fun i => ((t.literal i).1.val, (t.literal i).2)

/-- The original list is recovered from a triangle constructed by `ofClause`. -/
theorem ClauseTriangle.toClause_ofClause {n : ℕ} (c : CNFClause) (h₃ : c.length = 3)
    (hd : (c.map Prod.fst).Nodup) (hn : ∀ l ∈ c, l.1 < n) :
    (ClauseTriangle.ofClause c h₃ hd hn).toClause = c := by
  apply List.ext_getElem
  · simp only [toClause, List.length_ofFn, h₃]
  · intro i h₁ h₂
    simp only [toClause, List.getElem_ofFn]
    rfl

/-- The triangle conversion retains every clause and its literal order. -/
theorem triangleFormula_toClauses {n : ℕ} (φ : CNF)
    (ht : ∀ c ∈ φ, c.length = 3 ∧ (c.map Prod.fst).Nodup)
    (hb : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n) :
    (triangleFormula φ ht hb).map ClauseTriangle.toClause = φ := by
  simp only [triangleFormula, List.map_map]
  have h (c : {c // c ∈ φ}) : (ClauseTriangle.ofClause c.val (ht c.val c.prop).1
      (ht c.val c.prop).2 (hb c.val c.prop)).toClause = c.val :=
    ClauseTriangle.toClause_ofClause c.val _ _ _
  have hm : (ClauseTriangle.toClause ∘ fun (c : {c // c ∈ φ}) =>
      ClauseTriangle.ofClause c.val (ht c.val c.prop).1 (ht c.val c.prop).2 (hb c.val c.prop)) =
        Subtype.val := funext h
  rw [hm]
  simp

/-- A corner's data with the finite variable bound forgotten. -/
def TriangleFormula.cornerData {n : ℕ} (φ : TriangleFormula n) (i : φ.Corner) : ℕ × Bool :=
  ((φ.literalAt i).1.val, (φ.literalAt i).2)

/-- The lexicographic corner list visits the literal list in the same order. -/
theorem TriangleFormula.corners_map_data {n : ℕ} (φ : TriangleFormula n) :
    φ.corners.map φ.cornerData = φ.flatMap ClauseTriangle.toClause := by
  change (((List.finRange φ.length).flatMap fun i =>
    (List.finRange 3).map (fun j => (i, j))).map φ.cornerData) = _
  rw [List.map_flatMap]
  have h (i : Fin φ.length) : ((List.finRange 3).map (fun j => (i, j))).map φ.cornerData =
      (φ.get i).toClause := by
    rw [List.map_map]
    exact List.ofFn_eq_map.symm
  have h' : (fun (i : Fin φ.length) => ((List.finRange 3).map (fun j => (i, j))).map φ.cornerData) =
      (fun i => (φ.get i).toClause) := funext h
  rw [h']
  have hList : (List.finRange φ.length).map φ.get = φ := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp
  calc
    _ = ((List.finRange φ.length).map φ.get).flatMap ClauseTriangle.toClause := by
      rw [List.flatMap_map]
    _ = _ := congrArg (fun ts => ts.flatMap ClauseTriangle.toClause) hList

/-- The compact formula's flattened literal list is exactly the prepared triangle corners. -/
theorem prepareTriangles_cornerData (φ : CNF) (hw : ∀ c ∈ φ, c.length ≤ 3) :
    (prepareTriangles φ hw).corners.map (prepareTriangles φ hw).cornerData =
      (compactFormula (prepareFormula φ)).flatten := by
  rw [TriangleFormula.corners_map_data]
  change ((prepareTriangles φ hw).map ClauseTriangle.toClause).flatten = _
  rw [prepareTriangles, triangleFormula_toClauses]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation
