/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BChromaticNumberDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.BChromaticNumber

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : BChromaticNumberInstance) :
    bChromaticNumberDec (bitEncode i) = true ↔ WellFormed i ∧ BChromaticNumberFeasible i := by
  simp [bChromaticNumberDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`; bound `K`. -/
private abbrev edge (K : ℕ) : BChromaticNumberInstance := (2, [(0, 1)], K)

/-- Two vertices without an edge; bound `K`. -/
private abbrev noEdge (K : ℕ) : BChromaticNumberInstance := (2, [], K)

/-- The two vertices of `edge` are adjacent. -/
private theorem edge_adj (K : ℕ) : (Graph (edge K)).Adj 0 1 := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- Coloring the ends of the edge `0` and `1` is a b-coloring: each end sees the other color. -/
private theorem edge_feasible : BChromaticNumberFeasible (edge 2) := by
  refine ⟨2, le_rfl, SimpleGraph.Coloring.mk (fun v => v) fun h => h.ne, fun a => ?_⟩
  fin_cases a
  · exact ⟨0, rfl, fun b hb => ⟨1, edge_adj 2, by
    fin_cases b <;> first | (exfalso; exact hb rfl) | rfl⟩⟩
  · exact ⟨1, rfl, fun b hb => ⟨0, (edge_adj 2).symm, by
    fin_cases b <;> first | (exfalso; exact hb rfl) | rfl⟩⟩

/-- Without edges no vertex of color `0` has a neighbor of color `1`, so no b-coloring has two
or more colors. -/
private theorem noEdge_infeasible : ¬ BChromaticNumberFeasible (noEdge 2) := by
  rintro ⟨k, hk, c, hb⟩
  have hk' : 2 ≤ k := hk
  obtain ⟨v, -, h⟩ := hb ⟨0, by omega⟩
  obtain ⟨w, hadj, -⟩ := h ⟨1, by omega⟩ (by simp [Fin.ext_iff])
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hadj

/-- The decision problem accepts the encoding of `edge 2`. -/
example : bChromaticNumberDec (bitEncode (edge 2)) = true := by
  have hw : WellFormed (edge 2) := by unfold WellFormed; decide
  simp [bChromaticNumberDec, bitDecode_bitEncode, hw, edge_feasible]

/-- It rejects the encoding of the well-formed instance `noEdge 2`. -/
example : WellFormed (noEdge 2) ∧ bChromaticNumberDec (bitEncode (noEdge 2)) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [bChromaticNumberDec, bitDecode_bitEncode, noEdge_infeasible]⟩

/-- A proper coloring need not be a b-coloring: with three colors on the edge, color `2` is
unused, so no vertex of color `2` sees the other colors. -/
example : ¬ IsBColoring (SimpleGraph.Coloring.mk (G := Graph (edge 3))
    (fun v => (Fin.castLE (by decide) v : Fin 3)) fun h e => h.ne (Fin.castLE_injective _ e)) := by
  intro h
  obtain ⟨v, hv, -⟩ := h 2
  fin_cases v <;> exact absurd hv (by decide)

/-- Malformed: the edge listed in both orientations. The graph is the same edge, so the
feasibility predicate alone accepts the instance; `WellFormed` rejects it. -/
example : BChromaticNumberFeasible ((2, [(0, 1), (1, 0)], 2) : BChromaticNumberInstance) ∧
    bChromaticNumberDec
      (bitEncode ((2, [(0, 1), (1, 0)], 2) : BChromaticNumberInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (1, 0)], 2) : BChromaticNumberInstance) := by
    unfold WellFormed; decide
  have hadj : (Graph ((2, [(0, 1), (1, 0)], 2) : BChromaticNumberInstance)).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨⟨2, le_rfl, SimpleGraph.Coloring.mk (fun v => v) fun h => h.ne, fun a => ?_⟩, by
    simp [bChromaticNumberDec, bitDecode_bitEncode, hw]⟩
  fin_cases a
  · exact ⟨0, rfl, fun b hb => ⟨1, hadj, by
    fin_cases b <;> first | (exfalso; exact hb rfl) | rfl⟩⟩
  · exact ⟨1, rfl, fun b hb => ⟨0, hadj.symm, by
    fin_cases b <;> first | (exfalso; exact hb rfl) | rfl⟩⟩

/-- Malformed: a self-loop, and an endpoint out of range. -/
example : ¬ WellFormed ((2, [(1, 1)], 2) : BChromaticNumberInstance) ∧
    ¬ WellFormed ((2, [(0, 2)], 2) : BChromaticNumberInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : bChromaticNumberDec [true] = false := by
  have h : bitDecode (α := BChromaticNumberInstance) [true] = none := rfl
  simp [bChromaticNumberDec, h]

end MetaMathlibExt.Complexity.NPComplete.BChromaticNumber
