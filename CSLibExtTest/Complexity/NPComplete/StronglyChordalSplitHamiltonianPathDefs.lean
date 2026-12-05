/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StronglyChordalSplitHamiltonianPathDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.StronglyChordalSplitHamiltonianPath

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance Graph HamiltonianPathUndirectedFeasible)

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : HamiltonianPathUndirectedInstance := (3, [(0, 1), (1, 2), (0, 2)])

/-- The 4-cycle `0 - 1 - 2 - 3 - 0`. -/
private abbrev c4 : HamiltonianPathUndirectedInstance := (4, [(0, 1), (1, 2), (2, 3), (0, 3)])

private theorem triangle_graph : Graph triangle = ⊤ := by
  show Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

private theorem two_graph : Graph ((2, []) : HamiltonianPathUndirectedInstance) = ⊥ := by
  ext u v
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- A graph on three vertices is strongly chordal: it has no induced cycle on four or more
vertices and no cycle of length six or more. -/
private theorem stronglyChordal_of_three (G : SimpleGraph (Fin 3)) : IsStronglyChordal G := by
  refine ⟨fun k hk ⟨e⟩ => ?_, fun v c hc _ h6 => ?_⟩
  · have := Fintype.card_le_of_injective e e.injective
    simp at this
    omega
  · have := hc.length_le_natCard
    simp at this
    omega

/-- A graph with no edge is strongly chordal: it contains no cycle at all. -/
private theorem stronglyChordal_bot (n : ℕ) : IsStronglyChordal (⊥ : SimpleGraph (Fin n)) := by
  refine ⟨fun k hk ⟨e⟩ => ?_, fun v c hc _ _ => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have h : (SimpleGraph.cycleGraph (m + 2)).Adj 0 1 := by
      rw [SimpleGraph.cycleGraph_adj]
      simp
    exact (SimpleGraph.bot_adj _ _).1 (e.map_adj_iff.2 h)
  · cases c with
    | nil => exact (SimpleGraph.Walk.not_isCycle_nil hc).elim
    | cons h _ => exact ((SimpleGraph.bot_adj _ _).1 h).elim

/-- The 4-cycle is its own induced 4-cycle, so it is not strongly chordal. -/
private theorem c4_not_stronglyChordal : ¬ IsStronglyChordal (Graph c4) := by
  rintro ⟨h, -⟩
  refine h 4 le_rfl ⟨{ toFun := id, inj' := fun _ _ h => h, map_rel_iff' := ?_ }⟩
  intro a b
  show (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3), (0, 3)]).Adj a b ↔
    (SimpleGraph.cycleGraph (2 + 2)).Adj a b
  rw [SimpleGraph.cycleGraph_adj]
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  revert a b
  decide

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HamiltonianPathUndirectedInstance) :
    stronglyChordalSplitHamiltonianPathDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianPathUndirectedFeasible i := by
  simp [stronglyChordalSplitHamiltonianPathDec, bitDecode_bitEncode]

/-- The triangle is a strongly chordal split graph (one clique) with the Hamiltonian path
`0, 1, 2`: accepted. -/
example : stronglyChordalSplitHamiltonianPathDec (bitEncode triangle) = true := by
  have hw : WellFormed triangle := by
    refine ⟨by unfold HamiltonianPathUndirected.WellFormed; decide, ?_,
      stronglyChordal_of_three _⟩
    rw [triangle_graph]
    exact ⟨Finset.univ, fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩
  have hf : HamiltonianPathUndirectedFeasible triangle := by
    refine ⟨[0, 1, 2], by decide, by decide, by decide, fun j h => ?_⟩
    rw [triangle_graph, SimpleGraph.top_adj]
    have hj : j < 2 := by simp at h; omega
    interval_cases j <;> simp
  simp [stronglyChordalSplitHamiltonianPathDec, bitDecode_bitEncode, hw, hf]

/-- Two isolated vertices form a strongly chordal split graph (the clique `{0}` and the
independent `{1}`) with no Hamiltonian path: a well-formed no-instance. -/
example : WellFormed ((2, []) : HamiltonianPathUndirectedInstance) ∧
    stronglyChordalSplitHamiltonianPathDec
      (bitEncode ((2, []) : HamiltonianPathUndirectedInstance)) = false := by
  have hw : WellFormed ((2, []) : HamiltonianPathUndirectedInstance) := by
    refine ⟨by unfold HamiltonianPathUndirected.WellFormed; decide, ?_, ?_⟩
    · rw [two_graph]
      exact ⟨{0}, by simp, fun x _ y _ _ h => h⟩
    · rw [two_graph]
      exact stronglyChordal_bot 2
  have hf : ¬ HamiltonianPathUndirectedFeasible ((2, []) : HamiltonianPathUndirectedInstance) := by
    rintro ⟨p, -, hl, -, ha⟩
    have := ha 0 (by simp at hl; omega)
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at this
  exact ⟨hw, by simp [stronglyChordalSplitHamiltonianPathDec, bitDecode_bitEncode, hf]⟩

/-- The 4-cycle has the Hamiltonian path `0, 1, 2, 3` but is not strongly chordal, so it is
malformed. -/
example : ¬ WellFormed c4 := fun h => c4_not_stronglyChordal h.2.2

/-- An instance needs at least one vertex. -/
example : ¬ WellFormed ((0, []) : HamiltonianPathUndirectedInstance) := fun h =>
  absurd h.1.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : stronglyChordalSplitHamiltonianPathDec [true] = false := by
  have h : bitDecode (α := HamiltonianPathUndirectedInstance) [true] = none := rfl
  simp [stronglyChordalSplitHamiltonianPathDec, h]

end MetaMathlibExt.Complexity.NPComplete.StronglyChordalSplitHamiltonianPath
