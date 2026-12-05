/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LineGraphHamiltonianPathDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianPath

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HamiltonianPathUndirectedInstance) :
    lineGraphHamiltonianPathDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianPathUndirectedFeasible (toLineGraphInstance i) := by
  simp [lineGraphHamiltonianPathDec, bitDecode_bitEncode]

/-- The two edges of the path `0 - 1 - 2` share the vertex `1`: its line graph is one edge. -/
example : lineEdges (3, [(0, 1), (1, 2)]) = [(0, 1)] := by decide

/-- The line graph of the path `0 - 1 - 2 - 3` is a path on its three edges. -/
example : lineEdges (4, [(0, 1), (1, 2), (2, 3)]) = [(0, 1), (1, 2)] := by decide

/-- The three edges of a star pairwise share the centre: its line graph is a triangle. -/
example : lineEdges (4, [(0, 1), (0, 2), (0, 3)]) = [(0, 1), (0, 2), (1, 2)] := by decide

/-- The line graph has one vertex per listed edge. -/
example : toLineGraphInstance (4, [(0, 1), (2, 3)]) = (2, []) := by decide

/-- The single edge `0 - 1` has the Hamiltonian path `0, 1`. -/
private theorem edge_feasible : HamiltonianPathUndirectedFeasible (2, [(0, 1)]) := by
  refine ⟨[0, 1], by decide, rfl, fun v => by fin_cases v <;> simp, fun j hj => ?_⟩
  obtain rfl : j = 0 := by simp at hj; omega
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- Two isolated vertices have no Hamiltonian path: the two vertices of a path are adjacent. -/
private theorem two_not_feasible : ¬ HamiltonianPathUndirectedFeasible (2, []) := by
  rintro ⟨path, -, hlen, -, hadj⟩
  have := hadj 0 (by omega)
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at this

/-- The path `0 - 1 - 2` is well formed, and its line graph, a single edge, has a Hamiltonian
path: the decision problem accepts it. -/
example : lineGraphHamiltonianPathDec (bitEncode ((3, [(0, 1), (1, 2)]) :
    HamiltonianPathUndirectedInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2)]) : HamiltonianPathUndirectedInstance) := by
    unfold WellFormed; decide
  have hf : HamiltonianPathUndirectedFeasible (toLineGraphInstance (3, [(0, 1), (1, 2)])) := by
    rw [show toLineGraphInstance (3, [(0, 1), (1, 2)]) = (2, [(0, 1)]) by decide]
    exact edge_feasible
  simp [lineGraphHamiltonianPathDec, bitDecode_bitEncode, hw, hf]

/-- Two disjoint edges are well formed, but they share no endpoint, so the line graph is two
isolated vertices with no Hamiltonian path: the decision problem rejects. -/
example : WellFormed ((4, [(0, 1), (2, 3)]) : HamiltonianPathUndirectedInstance) ∧
    lineGraphHamiltonianPathDec (bitEncode ((4, [(0, 1), (2, 3)]) :
      HamiltonianPathUndirectedInstance)) = false := by
  have h : ¬ HamiltonianPathUndirectedFeasible (toLineGraphInstance (4, [(0, 1), (2, 3)])) := by
    rw [show toLineGraphInstance (4, [(0, 1), (2, 3)]) = (2, []) by decide]
    exact two_not_feasible
  exact ⟨by unfold WellFormed; decide,
    by simp [lineGraphHamiltonianPathDec, bitDecode_bitEncode, h]⟩

/-- The problem asks for a Hamiltonian path of the line graph, not of the graph: two isolated
vertices have no Hamiltonian path, but their line graph has no vertices and the empty path, so
the decision problem accepts them. -/
example : ¬ HamiltonianPathUndirectedFeasible ((2, []) : HamiltonianPathUndirectedInstance) ∧
    lineGraphHamiltonianPathDec (bitEncode ((2, []) : HamiltonianPathUndirectedInstance)) =
      true := by
  have hw : WellFormed ((2, []) : HamiltonianPathUndirectedInstance) := by
    unfold WellFormed; decide
  have hf : HamiltonianPathUndirectedFeasible (toLineGraphInstance (2, [])) := by
    rw [show toLineGraphInstance (2, []) = (0, []) by decide]
    exact ⟨[], List.nodup_nil, rfl, fun v => v.elim0, fun j h => absurd h (by simp)⟩
  exact ⟨two_not_feasible, by simp [lineGraphHamiltonianPathDec, bitDecode_bitEncode, hw, hf]⟩

/-- An edge listed in both directions gives a triangle as line graph, which has the Hamiltonian
path `0, 1, 2`, but the instance is malformed. -/
example : HamiltonianPathUndirectedFeasible (toLineGraphInstance (3, [(0, 1), (1, 0), (1, 2)])) ∧
    lineGraphHamiltonianPathDec (bitEncode ((3, [(0, 1), (1, 0), (1, 2)]) :
      HamiltonianPathUndirectedInstance)) = false := by
  have h : ¬ WellFormed ((3, [(0, 1), (1, 0), (1, 2)]) : HamiltonianPathUndirectedInstance) := by
    unfold WellFormed; decide
  refine ⟨?_, by simp [lineGraphHamiltonianPathDec, bitDecode_bitEncode, h]⟩
  rw [show toLineGraphInstance (3, [(0, 1), (1, 0), (1, 2)]) = (3, [(0, 1), (0, 2), (1, 2)]) by
    decide]
  refine ⟨[0, 1, 2], by decide, rfl, fun v => by fin_cases v <;> simp, fun j hj => ?_⟩
  have : j = 0 ∨ j = 1 := by simp at hj; omega
  rcases this with rfl | rfl <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The vertex count must be positive. -/
example : ¬ WellFormed ((0, []) : HamiltonianPathUndirectedInstance) := fun h =>
  absurd h.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : lineGraphHamiltonianPathDec [true] = false := by
  have h : bitDecode (α := HamiltonianPathUndirectedInstance) [true] = none := rfl
  simp [lineGraphHamiltonianPathDec, h]

end MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianPath
