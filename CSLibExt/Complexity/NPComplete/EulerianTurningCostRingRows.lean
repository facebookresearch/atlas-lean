/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRailRows
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingEdgeLoop

/-!
# Matching both ring edge blocks to the canonical numbering

A terminal edge's position depends on its side, in addition to its junction index. The emitter
uses the left terminal before the right, matching the Boolean order in the graph enumeration.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.OrderedEnumeration

variable {n : ℕ} (φ : TriangleFormula n)

/-- The endpoint numbers of a ring terminal edge. -/
theorem printedTerminal (v : φ.UsedVariable) (i : Fin (φ.ringSize v)) (s : Bool) :
    φ.printedEdge (φ.ringEdge v (.inr (i, s))) =
      (3 * φ.ringJunctionOffset v + i.val,
        3 * φ.ringJunctionOffset v + φ.ringSize v + 2 * i.val + s.toNat) := by
  change ((φ.reductionVertices.numbering (φ.junctionVertex v i)).val,
    (φ.reductionVertices.numbering (.inl ⟨v, .inr (i, s)⟩)).val) = _
  rw [φ.reductionJunction_numbering, φ.reductionRingTerminal_numbering]

/-- The arithmetic emitter has the same terminal rows in the same order as the graph. -/
theorem printedRingTerminals_eq (v : φ.UsedVariable) :
    (((fin (φ.ringSize v)).prod OrderedEnumeration.bool).entries.map fun p =>
      φ.printedEdge (φ.ringEdge v (.inr p))) =
        Machine.ringTerminalRows (3 * φ.ringJunctionOffset v) (φ.ringSize v) := by
  have hrange : (List.finRange (φ.ringSize v)).map Fin.val = List.range (φ.ringSize v) := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_finRange, List.length_range]
    · intro i hi₁ hi₂
      simp
  change (((List.finRange (φ.ringSize v)).product [false, true]).map fun p =>
    φ.printedEdge (φ.ringEdge v (.inr p))) = _
  unfold Machine.ringTerminalRows
  rw [← hrange, List.flatMap_map]
  change (((List.finRange (φ.ringSize v)).flatMap fun i =>
    ([false, true] : List Bool).map (fun s => (i, s))).map fun p =>
      φ.printedEdge (φ.ringEdge v (.inr p))) = _
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  change [φ.printedEdge (φ.ringEdge v (.inr (i, false))),
    φ.printedEdge (φ.ringEdge v (.inr (i, true)))] =
      Machine.terminalRowsAt (3 * φ.ringJunctionOffset v) i.val (φ.ringSize v - 1 - i.val)
  rw [φ.printedTerminal, φ.printedTerminal]
  let b := 3 * φ.ringJunctionOffset v
  let m := φ.ringSize v
  have hEq : b + m + 2 * i.val = b + (m - 1 - i.val) + 3 * i.val + 1 := by
    have hi : i.val < m := i.isLt
    omega
  change [(b + i.val, b + m + 2 * i.val + 0), (b + i.val, b + m + 2 * i.val + 1)] =
    Machine.terminalRowsAt b i.val (m - 1 - i.val)
  rw [hEq]
  rfl

/-- Rails and terminals together give exactly the edge rows of the original ring. -/
theorem printedRingRows_eq (v : φ.UsedVariable) :
    (ringEdgeEnumeration (φ.ringSize v)).entries.map (fun e => φ.printedEdge (φ.ringEdge v e)) =
      Machine.ringRows (3 * φ.ringJunctionOffset v) (φ.ringSize v) := by
  change (((((fin (φ.ringSize v)).prod (fin 3)).entries.map Sum.inl) ++
    (((fin (φ.ringSize v)).prod OrderedEnumeration.bool).entries.map Sum.inr)).map
      fun e => φ.printedEdge (φ.ringEdge v e)) = _
  rw [List.map_append, List.map_map, List.map_map]
  change (((fin (φ.ringSize v)).prod (fin 3)).entries.map fun p =>
    φ.printedEdge (φ.ringEdge v (.inl p))) ++
    (((fin (φ.ringSize v)).prod OrderedEnumeration.bool).entries.map fun p =>
      φ.printedEdge (φ.ringEdge v (.inr p))) = _
  rw [φ.printedRingRails_eq, φ.printedRingTerminals_eq]
  rfl

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
