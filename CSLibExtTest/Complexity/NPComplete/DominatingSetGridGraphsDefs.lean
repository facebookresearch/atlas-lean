/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingSetGridGraphsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetGridGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit (gridEdges)
open DominatingSet (DominatingSetFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility of the
converted DOMINATING SET instance. -/
example (i : DominatingSetGridGraphsInstance) :
    dominatingSetGridGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ DominatingSetFeasible (toDominatingSetInstance i) := by
  simp [dominatingSetGridGraphsDec, bitDecode_bitEncode]

/-- The sites `(0, 0)` and `(1, 0)` are adjacent in the grid. -/
private abbrev adjacentPair : DominatingSetGridGraphsInstance :=
  ([((0, 0), (0, 0)), ((1, 0), (0, 0))], 1)

/-- The sites `(0, 0)` and `(2, 0)` are not adjacent in the grid. -/
private abbrev farPair : DominatingSetGridGraphsInstance :=
  ([((0, 0), (0, 0)), ((2, 0), (0, 0))], 1)

/-- The conversion keeps one vertex per list entry and the grid edge between them. -/
example : toDominatingSetInstance adjacentPair = (2, [(0, 1)], 1) := by
  unfold toDominatingSetInstance; decide

/-- Sites at distance two get no edge. -/
example : toDominatingSetInstance farPair = (2, [], 1) := by
  unfold toDominatingSetInstance; decide

/-- A repeated site is listed twice: the conversion makes two vertices with no edge between
them. -/
example : toDominatingSetInstance ([((1, 0), (0, 0)), ((1, 0), (0, 0))], 1) = (2, [], 1) := by
  unfold toDominatingSetInstance; decide

/-- One endpoint of a grid edge dominates both sites: accepted with `K = 1`. -/
example : dominatingSetGridGraphsDec (bitEncode adjacentPair) = true := by
  have hw : WellFormed adjacentPair :=
    ⟨by unfold GridGraphHamiltonianCircuit.WellFormed; decide, by decide, by decide⟩
  have he : toDominatingSetInstance adjacentPair = (2, [(0, 1)], 1) := by
    unfold toDominatingSetInstance; decide
  have hf : DominatingSetFeasible (toDominatingSetInstance adjacentPair) := by
    rw [he]
    refine ⟨{0}, by decide, fun v => ?_⟩
    fin_cases v
    · exact Or.inl (by simp)
    · exact Or.inr ⟨0, by simp, by simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph,
        SimpleGraph.fromRel_adj]⟩
  simp [dominatingSetGridGraphsDec, bitDecode_bitEncode, hw, hf]

/-- Two sites at distance two are not adjacent, so one vertex cannot dominate both: the
well-formed instance is rejected with `K = 1`. -/
example : dominatingSetGridGraphsDec (bitEncode farPair) = false := by
  have hw : WellFormed farPair :=
    ⟨by unfold GridGraphHamiltonianCircuit.WellFormed; decide, by decide, by decide⟩
  have he : toDominatingSetInstance farPair = (2, [], 1) := by
    unfold toDominatingSetInstance; decide
  have hf : ¬ DominatingSetFeasible (toDominatingSetInstance farPair) := by
    rw [he]
    rintro ⟨S, hS, hdom⟩
    have mem : ∀ v : Fin 2, v ∈ S := fun v => by
      rcases hdom v with h | ⟨u, -, hu⟩
      · exact h
      · simp [DominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at hu
    have := Finset.card_le_card (fun v _ => mem v : (Finset.univ : Finset (Fin 2)) ⊆ S)
    simp at this hS
    omega
  simp [dominatingSetGridGraphsDec, bitDecode_bitEncode, hw, hf]

/-- List entries versus sites: `(1, 0) - (0, 0)` and `(2, 1) - (0, 0)` are different entries
for the same site `(1, 0)`, so the instance is malformed. -/
example : ¬ WellFormed ([((1, 0), (0, 0)), ((2, 1), (0, 0))], 2) := fun h =>
  absurd h.1 (by unfold GridGraphHamiltonianCircuit.WellFormed; decide)

/-- A site listed twice is malformed, although its two copies are dominated by two vertices. -/
example : DominatingSetFeasible
      (toDominatingSetInstance ([((1, 0), (0, 0)), ((1, 0), (0, 0))], 2)) ∧
    ¬ WellFormed ([((1, 0), (0, 0)), ((1, 0), (0, 0))], 2) := by
  have he : toDominatingSetInstance ([((1, 0), (0, 0)), ((1, 0), (0, 0))], 2) = (2, [], 2) := by
    unfold toDominatingSetInstance; decide
  refine ⟨?_, fun h => absurd h.1 (by unfold GridGraphHamiltonianCircuit.WellFormed; decide)⟩
  rw [he]
  exact ⟨Finset.univ, by simp, fun v => Or.inl (Finset.mem_univ v)⟩

/-- The bound must satisfy `0 < K ≤ |V|`. -/
example : ¬ WellFormed ([((0, 0), (0, 0))], 0) ∧ ¬ WellFormed ([((0, 0), (0, 0))], 2) :=
  ⟨fun h => absurd h.2.1 (by decide), fun h => absurd h.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : dominatingSetGridGraphsDec [true] = false := by
  have h : bitDecode (α := DominatingSetGridGraphsInstance) [true] = none := rfl
  simp [dominatingSetGridGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetGridGraphs
