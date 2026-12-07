/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitGivenHamiltonianPathDefs

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitGivenHamiltonianPath

open SimpleGraph
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : HamiltonianCircuitGivenHamiltonianPathInstance) :
    hamiltonianCircuitGivenHamiltonianPathDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCircuitGivenHamiltonianPathFeasible i := by
  simp [hamiltonianCircuitGivenHamiltonianPathDec, bitDecode_bitEncode]

/-- The triangle on `0, 1, 2` with the Hamiltonian path `0, 1, 2`. -/
private abbrev triangle : HamiltonianCircuitGivenHamiltonianPathInstance :=
  (3, [(0, 1), (1, 2), (2, 0)], [0, 1, 2])

/-- The single edge `0 - 1` with the Hamiltonian path `0, 1`. -/
private abbrev edge : HamiltonianCircuitGivenHamiltonianPathInstance := (2, [(0, 1)], [0, 1])

/-- The triangle is well formed. -/
example : WellFormed triangle := by unfold WellFormed; decide

/-- The single edge is well formed: `0, 1` is a Hamiltonian path of it. -/
example : WellFormed edge := by unfold WellFormed; decide

/-- The one-vertex graph with the one-vertex path is well formed. -/
example : WellFormed ((1, [], [0]) : HamiltonianCircuitGivenHamiltonianPathInstance) := by
  unfold WellFormed; decide

/-- The triangle is feasible, with the Hamiltonian cycle `0, 1, 2, 0`. -/
private theorem triangle_feasible : HamiltonianCircuitGivenHamiltonianPathFeasible triangle := by
  have h01 : (Graph triangle).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph triangle).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h20 : (Graph triangle).Adj 2 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨0, .cons h01 (.cons h12 (.cons h20 .nil)), ?_⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

/-- Feasibility asks for `Walk.IsHamiltonianCycle` directly, with no separate size bound: the
single edge has no Hamiltonian cycle, since a cycle has length at least three while a Hamiltonian
cycle here has length two. -/
private theorem edge_not_feasible : ¬ HamiltonianCircuitGivenHamiltonianPathFeasible edge := by
  rintro ⟨_, p, hp⟩
  have := hp.length_eq
  have := hp.three_le_length
  simp_all

/-- The one-vertex graph has no Hamiltonian cycle either. -/
example : ¬ HamiltonianCircuitGivenHamiltonianPathFeasible
    ((1, [], [0]) : HamiltonianCircuitGivenHamiltonianPathInstance) := by
  rintro ⟨_, p, hp⟩
  have := hp.length_eq
  have := hp.three_le_length
  simp_all

/-- The decision problem accepts the encoding of the triangle. -/
example : hamiltonianCircuitGivenHamiltonianPathDec (bitEncode triangle) = true := by
  have hw : WellFormed triangle := by unfold WellFormed; decide
  simp [hamiltonianCircuitGivenHamiltonianPathDec, bitDecode_bitEncode, hw, triangle_feasible]

/-- It rejects the encoding of the single edge, a well-formed instance with no Hamiltonian
cycle. -/
example : hamiltonianCircuitGivenHamiltonianPathDec (bitEncode edge) = false := by
  simp [hamiltonianCircuitGivenHamiltonianPathDec, bitDecode_bitEncode, edge_not_feasible]

/-- It rejects the triangle given with a list that is not a Hamiltonian path (it misses `2`):
the graph is Hamiltonian, and only well formedness rejects it. -/
example : HamiltonianCircuitGivenHamiltonianPathFeasible
      ((3, [(0, 1), (1, 2), (2, 0)], [0, 1]) : HamiltonianCircuitGivenHamiltonianPathInstance) ∧
    hamiltonianCircuitGivenHamiltonianPathDec (bitEncode
      ((3, [(0, 1), (1, 2), (2, 0)], [0, 1]) : HamiltonianCircuitGivenHamiltonianPathInstance)) =
      false := by
  have hw : ¬ WellFormed
      ((3, [(0, 1), (1, 2), (2, 0)], [0, 1]) : HamiltonianCircuitGivenHamiltonianPathInstance) := by
    unfold WellFormed; decide
  exact ⟨triangle_feasible,
    by simp [hamiltonianCircuitGivenHamiltonianPathDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: consecutive entries `0, 2` of the given list are not joined by an edge. -/
example : ¬ WellFormed
    ((3, [(0, 1), (1, 2)], [0, 2, 1]) : HamiltonianCircuitGivenHamiltonianPathInstance) := by
  unfold WellFormed; decide

/-- Malformed: the given list repeats a vertex. -/
example : ¬ WellFormed
    ((2, [(0, 1)], [0, 0]) : HamiltonianCircuitGivenHamiltonianPathInstance) := by
  unfold WellFormed; decide

/-- Malformed: the empty graph, which has no path. -/
example : ¬ WellFormed ((0, [], []) : HamiltonianCircuitGivenHamiltonianPathInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : hamiltonianCircuitGivenHamiltonianPathDec [true] = false := by
  have h : bitDecode (α := HamiltonianCircuitGivenHamiltonianPathInstance) [true] = none := rfl
  simp [hamiltonianCircuitGivenHamiltonianPathDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitGivenHamiltonianPath
