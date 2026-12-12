/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LineGraphHamiltonianCircuitDefs

namespace MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianCircuit

open _root_.SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The triangle on the vertices `0, 1, 2`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- The triangle with its first edge listed in both directions. -/
private abbrev triangleDoubled : HamiltonianCycleUndirectedInstance :=
  (3, [(0, 1), (1, 0), (1, 2), (2, 0)])

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : HamiltonianCycleUndirectedInstance) :
    lineGraphHamiltonianCircuitDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [lineGraphHamiltonianCircuitDec, bitDecode_bitEncode]

/-- The three edges of the triangle `⊤` on `Fin 3`, numbered `0, 1, 2`. -/
private def topEdge (v : Fin 3) : (⊤ : SimpleGraph (Fin 3)).edgeSet :=
  if v = 0 then ⟨s(0, 1), by simp⟩ else if v = 1 then ⟨s(1, 2), by simp⟩ else ⟨s(0, 2), by simp⟩

/-- Numbering the edges of the complete graph on three vertices is a bijection. -/
private theorem topEdge_bijective : Function.Bijective topEdge := by
  decide

/-- Two numbered edges of the triangle are adjacent in its line graph exactly when the numbers
differ. -/
private theorem topEdge_adj : ∀ a b : Fin 3, (topEdge a ≠ topEdge b ∧
    ∃ v, v ∈ (topEdge a : Sym2 (Fin 3)) ∧ v ∈ (topEdge b : Sym2 (Fin 3))) ↔ a ≠ b := by
  decide

/-- The triangle is the line graph of the triangle: any two of its edges share a vertex. -/
private theorem triangle_isLineGraph (E : List (ℕ × ℕ))
    (hE : ∀ a b : Fin 3, (Graph (3, E)).Adj a b ↔ a ≠ b) :
    MetaMathlibExt.SimpleGraph.IsLineGraph (Graph (3, E)) := by
  refine ⟨3, ⊤, ⟨⟨Equiv.ofBijective topEdge topEdge_bijective, fun {a b} => ?_⟩⟩⟩
  rw [hE, lineGraph_adj_iff_exists, Equiv.ofBijective_apply, Equiv.ofBijective_apply]
  exact topEdge_adj a b

/-- Adjacency in the triangle, with or without the doubled edge, is just distinctness. -/
private theorem triangle_adj (E : List (ℕ × ℕ)) (hE : E = triangle.2 ∨ E = triangleDoubled.2)
    (a b : Fin 3) : (Graph (3, E)).Adj a b ↔ a ≠ b := by
  rcases hE with rfl | rfl <;>
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj] <;> revert a b <;> decide

/-- The closed walk `0, 1, 2, 0` around a graph whose edges include those of the triangle. -/
private def triangleWalk (E : List (ℕ × ℕ)) (h01 : (Graph (3, E)).Adj 0 1)
    (h12 : (Graph (3, E)).Adj 1 2) (h20 : (Graph (3, E)).Adj 2 0) :
    (Graph (3, E)).Walk 0 0 :=
  .cons h01 (.cons h12 (.cons h20 .nil))

/-- The triangle, with or without the doubled edge, is feasible. -/
private theorem triangle_feasible (E : List (ℕ × ℕ)) (hE : E = triangle.2 ∨ E = triangleDoubled.2) :
    HamiltonianCycleUndirectedFeasible (3, E) := by
  have h a b := triangle_adj E hE a b
  refine ⟨le_rfl, fun _ => ⟨0, triangleWalk E ((h 0 1).mpr (by decide)) ((h 1 2).mpr (by decide))
    ((h 2 0).mpr (by decide)), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, ?_⟩
  · simp [triangleWalk, Walk.cons_isCycle_iff, Walk.cons_isPath_iff]
  · simp [triangleWalk]

/-- The decision problem accepts the triangle, a Hamiltonian line graph. -/
example : lineGraphHamiltonianCircuitDec (bitEncode triangle) = true := by
  have hw : WellFormed triangle :=
    ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide,
      triangle_isLineGraph _ (triangle_adj _ (Or.inl rfl))⟩
  simp [lineGraphHamiltonianCircuitDec, bitDecode_bitEncode, hw,
    triangle_feasible _ (Or.inl rfl)]

/-- The single edge of the complete graph on two vertices. -/
private def k2Edge (_ : Fin 1) : (⊤ : SimpleGraph (Fin 2)).edgeSet := ⟨s(0, 1), by simp⟩

/-- The one-vertex graph is the line graph of a single edge. -/
private theorem point_isLineGraph : MetaMathlibExt.SimpleGraph.IsLineGraph (Graph (1, [])) := by
  refine ⟨2, ⊤, ⟨⟨Equiv.ofBijective k2Edge (by decide), fun {a b} => ?_⟩⟩⟩
  rw [Subsingleton.elim a b]
  simp

/-- The one-vertex graph is a well-formed line graph, Hamiltonian by Mathlib's convention, and
rejected only by the bound `3 ≤ n`. -/
example : WellFormed (1, []) ∧ (Graph (1, [])).IsHamiltonian ∧
    lineGraphHamiltonianCircuitDec
      (bitEncode ((1, []) : HamiltonianCycleUndirectedInstance)) = false := by
  have hf : ¬ HamiltonianCycleUndirectedFeasible (1, []) := fun h => absurd h.1 (by decide)
  refine ⟨⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, point_isLineGraph⟩,
    fun h => absurd h (by simp), ?_⟩
  simp [lineGraphHamiltonianCircuitDec, bitDecode_bitEncode, hf]

/-- The doubled triangle is feasible and a line graph, but its edge list is malformed, so the
decision problem rejects it. -/
example : HamiltonianCycleUndirectedFeasible triangleDoubled ∧
    MetaMathlibExt.SimpleGraph.IsLineGraph (Graph triangleDoubled) ∧
    lineGraphHamiltonianCircuitDec (bitEncode triangleDoubled) = false := by
  have hw : ¬ WellFormed triangleDoubled :=
    fun h => absurd h.1 (by unfold HamiltonianCycleUndirected.WellFormed; decide)
  exact ⟨triangle_feasible _ (Or.inr rfl), triangle_isLineGraph _ (triangle_adj _ (Or.inr rfl)),
    by simp [lineGraphHamiltonianCircuitDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : lineGraphHamiltonianCircuitDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [lineGraphHamiltonianCircuitDec, h]

end MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianCircuit
