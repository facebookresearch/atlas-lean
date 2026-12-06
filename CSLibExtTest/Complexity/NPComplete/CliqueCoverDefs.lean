/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CliqueCoverDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.CliqueCover

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : CliqueCoverInstance) :
    cliqueCoverDec (bitEncode i) = true ↔ WellFormed i ∧ CliqueCoverFeasible i := by
  simp [cliqueCoverDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`; bound `ℓ`. -/
private abbrev edge (l : ℕ) : CliqueCoverInstance := (2, [(0, 1)], l)

/-- Two vertices without an edge; bound `ℓ`. -/
private abbrev noEdge (l : ℕ) : CliqueCoverInstance := (2, [], l)

/-- The edge is one clique: give both vertices the label `0`. -/
private theorem edge_feasible : CliqueCoverFeasible (edge 1) := by
  refine ⟨fun _ => 0, fun u v huv _ => ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- With one label both vertices share it, so they would have to be adjacent. -/
private theorem noEdge_infeasible : ¬ CliqueCoverFeasible (noEdge 1) := by
  rintro ⟨c, hc⟩
  have h := hc 0 1 (by decide) (Subsingleton.elim _ _)
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h

/-- The decision problem accepts the encoding of `edge 1`. -/
example : cliqueCoverDec (bitEncode (edge 1)) = true := by
  have hw : WellFormed (edge 1) := by unfold WellFormed; decide
  simp [cliqueCoverDec, bitDecode_bitEncode, hw, edge_feasible]

/-- It rejects the encoding of the well-formed instance `noEdge 1`. -/
example : WellFormed (noEdge 1) ∧ cliqueCoverDec (bitEncode (noEdge 1)) = false :=
  ⟨by unfold WellFormed; decide, by simp [cliqueCoverDec, bitDecode_bitEncode, noEdge_infeasible]⟩

/-- Two labels cover the edgeless pair: each vertex is its own clique. -/
example : CliqueCoverFeasible (noEdge 2) :=
  ⟨fun v => v, fun _ _ huv h => absurd h huv⟩

/-- The bound `0` labels nothing, so it fails as soon as there is a vertex, and holds for the
graph with no vertices. -/
example : ¬ CliqueCoverFeasible ((1, [], 0) : CliqueCoverInstance) ∧
    CliqueCoverFeasible ((0, [], 0) : CliqueCoverInstance) :=
  ⟨fun ⟨c, _⟩ => (c 0).elim0, ⟨fun v => v.elim0, fun u => u.elim0⟩⟩

/-- Malformed: the edge listed in both orientations. Its graph is still the edge, so the
feasibility predicate alone accepts the instance; `WellFormed` rejects it. -/
example : CliqueCoverFeasible ((2, [(0, 1), (1, 0)], 1) : CliqueCoverInstance) ∧
    cliqueCoverDec (bitEncode ((2, [(0, 1), (1, 0)], 1) : CliqueCoverInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : CliqueCoverInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, fun u v huv _ => ?_⟩, by simp [cliqueCoverDec, bitDecode_bitEncode, hw]⟩
  fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- Malformed: a self-loop, and an endpoint out of range. -/
example : ¬ WellFormed ((2, [(1, 1)], 1) : CliqueCoverInstance) ∧
    ¬ WellFormed ((2, [(0, 2)], 1) : CliqueCoverInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : cliqueCoverDec [true] = false := by
  have h : bitDecode (α := CliqueCoverInstance) [true] = none := rfl
  simp [cliqueCoverDec, h]

end MetaMathlibExt.Complexity.NPComplete.CliqueCover
