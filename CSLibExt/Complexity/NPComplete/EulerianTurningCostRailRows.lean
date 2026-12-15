/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingNumbering
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRailLoop
import Mathlib.Data.List.FinRange

/-!
# Matching the rail emitter's row order to the numbered graph

The same endpoint pair is printed for all three rail indices, without changing the order or
removing any row. The arithmetic wraparound is exactly the successor used in the named graph.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.OrderedEnumeration

variable {n : ℕ} (φ : TriangleFormula n)

/-- The canonical ordered pair printed for a named edge. -/
def printedEdge (e : φ.ReductionEdge) : ℕ × ℕ :=
  ((φ.reductionVertices.numbering (φ.orderedEnds e).1).val,
    (φ.reductionVertices.numbering (φ.orderedEnds e).2).val)

/-- The target's edge list is the ordered list of printed named edges. -/
theorem numberedReduction_edgeRows_eq_map : φ.numberedReduction.edgeRows =
    φ.reductionEdges.entries.map φ.printedEdge := by
  unfold NumberedGraph.edgeRows
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_map]
  · intro i hi hj
    rw [List.getElem_ofFn, List.getElem_map]
    rfl

/-- The formula used to print the three rails agrees with the exact numbered graph endpoints. -/
theorem printedRail (v : φ.UsedVariable) (i : Fin (φ.ringSize v)) (r : Fin 3) :
    φ.printedEdge (φ.ringEdge v (.inl (i, r))) =
      (3 * φ.ringJunctionOffset v + i.val,
        3 * φ.ringJunctionOffset v + (if φ.ringSize v - 1 - i.val = 0 then 0 else i.val + 1)) := by
  change ((φ.reductionVertices.numbering (φ.junctionVertex v i)).val,
    (φ.reductionVertices.numbering (φ.junctionVertex v (junctionRingNext i))).val) = _
  rw [φ.reductionJunction_numbering, φ.reductionJunction_numbering]
  congr 1
  have h₀ : 0 < φ.ringSize v := (by have := φ.ringSize_ge_two v; omega)
  have hlt := i.isLt
  unfold junctionRingNext
  split
  · rename_i h
    have hne : φ.ringSize v - 1 - i.val ≠ 0 := by omega
    rw [ite_eq_right hne]
  · rename_i h
    have hz : φ.ringSize v - 1 - i.val = 0 := by omega
    rw [ite_eq_left hz]

/-- A rail triple has the same endpoint row at each of its three ordered indices. -/
theorem printedRingRails_eq (v : φ.UsedVariable) :
    (((fin (φ.ringSize v)).prod (fin 3)).entries.map fun p =>
      φ.printedEdge (φ.ringEdge v (.inl p))) =
        Machine.ringRailRows (3 * φ.ringJunctionOffset v) (φ.ringSize v) := by
  have hrange : (List.finRange (φ.ringSize v)).map Fin.val = List.range (φ.ringSize v) := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_finRange, List.length_range]
    · intro i hi₁ hi₂
      simp
  change (((List.finRange (φ.ringSize v)).product (List.finRange 3)).map fun p =>
    φ.printedEdge (φ.ringEdge v (.inl p))) = _
  unfold Machine.ringRailRows
  rw [← hrange, List.flatMap_map]
  change (((List.finRange (φ.ringSize v)).flatMap fun i =>
    (List.finRange 3).map (fun r => (i, r))).map fun p =>
      φ.printedEdge (φ.ringEdge v (.inl p))) = _
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  rw [List.map_map]
  have h : (fun r : Fin 3 => φ.printedEdge (φ.ringEdge v (.inl (i, r)))) =
      (fun _ : Fin 3 => (3 * φ.ringJunctionOffset v + i.val,
        3 * φ.ringJunctionOffset v + (if φ.ringSize v - 1 - i.val = 0 then 0 else i.val + 1))) := by
    funext r
    exact φ.printedRail v i r
  change (List.finRange 3).map (fun r => φ.printedEdge (φ.ringEdge v (.inl (i, r)))) = _
  rw [h]
  rfl

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
