/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GridGraphHamiltonianPathDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianPath

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GridGraphHamiltonianCircuitInstance) :
    gridGraphHamiltonianPathDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianPathUndirectedFeasible (toHamiltonianInstance i) := by
  simp [gridGraphHamiltonianPathDec, bitDecode_bitEncode]

/-- Adjacency in the graph of a HAMILTONIAN PATH instance is membership of either orientation. -/
private theorem graph_adj (i : HamiltonianPathUndirectedInstance) (u v : Fin i.1) :
    (HamiltonianPathUndirected.Graph i).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- Two vertices without an edge have no Hamiltonian path. -/
private theorem two_not_feasible : ¬ HamiltonianPathUndirectedFeasible ((2, []) :
    HamiltonianPathUndirectedInstance) := by
  rintro ⟨p, -, hlen, -, hadj⟩
  have := hadj 0 (by omega)
  rw [graph_adj] at this
  simp at this

/-- The four sites of the unit square, in the order `(0, 0)`, `(1, 0)`, `(0, 1)`, `(1, 1)`. -/
private abbrev square : GridGraphHamiltonianCircuitInstance :=
  [((0, 0), (0, 0)), ((1, 0), (0, 0)), ((0, 0), (1, 0)), ((1, 0), (1, 0))]

/-- The grid edges of the square join sites at distance one. -/
example : gridEdges square = [(0, 1), (0, 2), (1, 3), (2, 3)] := by decide

/-- A coordinate `1` can be written as `1 - 0` or as `2 - 1`: both give the same site. -/
example : site ((1, 0), (0, 0)) = site ((2, 1), (0, 0)) := by decide

/-- The square's grid graph is visited by `(0, 0)`, `(1, 0)`, `(1, 1)`, `(0, 1)`: the decision
problem accepts. -/
example : gridGraphHamiltonianPathDec (bitEncode square) = true := by
  have ht : toHamiltonianInstance square = (4, [(0, 1), (0, 2), (1, 3), (2, 3)]) := by decide
  have hw : WellFormed square := by
    refine ⟨by unfold GridGraphHamiltonianCircuit.WellFormed; decide, ?_⟩
    rw [ht]
    unfold HamiltonianPathUndirected.WellFormed
    decide
  have hf : HamiltonianPathUndirectedFeasible (toHamiltonianInstance square) := by
    rw [ht]
    exact ⟨[0, 1, 3, 2], by decide, rfl, by decide, fun j h => by
      have hj : j < 3 := by simp at h; omega
      rw [graph_adj]
      interval_cases j <;> simp⟩
  simp [gridGraphHamiltonianPathDec, bitDecode_bitEncode, hw, hf]

/-- The sites `(0, 0)` and `(2, 0)` are not adjacent, so their grid graph has no Hamiltonian path:
the decision problem rejects. -/
example : WellFormed ([((0, 0), (0, 0)), ((2, 0), (0, 0))] : GridGraphHamiltonianCircuitInstance) ∧
    gridGraphHamiltonianPathDec (bitEncode ([((0, 0), (0, 0)), ((2, 0), (0,
        0))] : GridGraphHamiltonianCircuitInstance)) = false := by
  have ht : toHamiltonianInstance ([((0, 0), (0, 0)), ((2, 0), (0,
      0))] : GridGraphHamiltonianCircuitInstance) = (2, []) := by
    decide
  have hf : ¬ HamiltonianPathUndirectedFeasible
      (toHamiltonianInstance ([((0, 0), (0, 0)), ((2, 0), (0,
          0))] : GridGraphHamiltonianCircuitInstance)) := by
    rw [ht]
    exact two_not_feasible
  refine ⟨⟨by unfold GridGraphHamiltonianCircuit.WellFormed; decide, ?_⟩,
    by simp [gridGraphHamiltonianPathDec, bitDecode_bitEncode, hf]⟩
  rw [ht]
  unfold HamiltonianPathUndirected.WellFormed
  decide

/-- The sites `(0, 0)`, `(1 - 0, 0)` and `(2 - 1, 0)`; the last two are the same site. -/
private abbrev dup : GridGraphHamiltonianCircuitInstance :=
  [((0, 0), (0, 0)), ((1, 0), (0, 0)), ((2, 1), (0, 0))]

/-- The site `(1, 0)` listed twice, once as `(1 - 0, 0)` and once as `(2 - 1, 0)`, is malformed;
its two copies are distinct, non-adjacent vertices, and the path `1, 0, 2` still visits all three:
the decision problem rejects it. -/
example : HamiltonianPathUndirectedFeasible (toHamiltonianInstance dup) ∧
    gridGraphHamiltonianPathDec (bitEncode dup) = false := by
  have ht : toHamiltonianInstance dup = (3, [(0, 1), (0, 2)]) := by decide
  have hw : ¬ WellFormed dup :=
    fun h => absurd h.1 (by unfold GridGraphHamiltonianCircuit.WellFormed; decide)
  refine ⟨?_, by simp [gridGraphHamiltonianPathDec, bitDecode_bitEncode, hw]⟩
  rw [ht]
  exact ⟨[1, 0, 2], by decide, rfl, by decide, fun j h => by
      have hj : j < 2 := by simp at h; omega
      rw [graph_adj]
      interval_cases j <;> simp⟩

/-- The empty list of sites has the empty Hamiltonian path, but the instance needs at least one
site. -/
example : HamiltonianPathUndirectedFeasible (toHamiltonianInstance
    ([] : GridGraphHamiltonianCircuitInstance)) ∧
    ¬ WellFormed ([] : GridGraphHamiltonianCircuitInstance) := by
  have ht : toHamiltonianInstance ([] : GridGraphHamiltonianCircuitInstance) = (0, []) := by decide
  refine ⟨?_, fun h => absurd h.2 ?_⟩ <;> rw [ht]
  · exact ⟨[], by simp, rfl, fun v => v.elim0, fun j h => absurd h (by simp)⟩
  · exact fun h => absurd h.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : gridGraphHamiltonianPathDec [true] = false := by
  have h : bitDecode (α := GridGraphHamiltonianCircuitInstance) [true] = none := rfl
  simp [gridGraphHamiltonianPathDec, h]

end MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianPath
