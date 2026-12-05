/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GridGraphMaxDegreeThreeHamiltonianPathDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.GridGraphMaxDegreeThreeHamiltonianPath

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit
  (GridGraphHamiltonianCircuitInstance toHamiltonianInstance)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance HamiltonianPathUndirectedFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GridGraphHamiltonianCircuitInstance) :
    gridGraphMaxDegreeThreeHamiltonianPathDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianPathUndirectedFeasible (toHamiltonianInstance i) := by
  simp [gridGraphMaxDegreeThreeHamiltonianPathDec, bitDecode_bitEncode]

/-- Adjacency in the graph of a HAMILTONIAN PATH instance is membership of either orientation. -/
private theorem graph_adj (i : HamiltonianPathUndirectedInstance) (u v : Fin i.1) :
    (HamiltonianPathUndirected.Graph i).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The degree of a vertex counts the other vertices listed with it in either orientation. -/
private theorem degree_eq (i : HamiltonianPathUndirectedInstance) (v : Fin i.1)
    [Fintype ((HamiltonianPathUndirected.Graph i).neighborSet v)] :
    (HamiltonianPathUndirected.Graph i).degree v = (Finset.univ.filter fun w : Fin i.1 =>
      v ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ i.2 ∨ ((w : ℕ), (v : ℕ)) ∈ i.2)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [graph_adj]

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

open Classical in
/-- Every site of the square has two neighbours, and `(0, 0)`, `(1, 0)`, `(1, 1)`, `(0, 1)` visits
them all: the decision problem accepts. -/
example : gridGraphMaxDegreeThreeHamiltonianPathDec (bitEncode square) = true := by
  have ht : toHamiltonianInstance square = (4, [(0, 1), (0, 2), (1, 3), (2, 3)]) := by decide
  have hw : WellFormed square := by
    refine ⟨by unfold GridGraphHamiltonianCircuit.WellFormed; decide, ?_⟩
    rw [ht]
    refine ⟨by unfold HamiltonianPathUndirected.WellFormed; decide, fun v => ?_⟩
    rw [degree_eq]
    revert v
    decide
  have hf : HamiltonianPathUndirectedFeasible (toHamiltonianInstance square) := by
    rw [ht]
    exact ⟨[0, 1, 3, 2], by decide, rfl, by decide, fun j h => by
      have hj : j < 3 := by simp at h; omega
      rw [graph_adj]
      interval_cases j <;> simp⟩
  simp [gridGraphMaxDegreeThreeHamiltonianPathDec, bitDecode_bitEncode, hw, hf]

/-- The two sites `(0, 0)` and `(2, 0)`. -/
private abbrev apart : GridGraphHamiltonianCircuitInstance := [((0, 0), (0, 0)), ((2, 0), (0, 0))]

open Classical in
/-- The sites `(0, 0)` and `(2, 0)` are not adjacent, so there is no Hamiltonian path: the decision
problem rejects. -/
example : WellFormed apart ∧
    gridGraphMaxDegreeThreeHamiltonianPathDec (bitEncode apart) = false := by
  have ht : toHamiltonianInstance apart = (2, []) := by decide
  have hw : WellFormed apart := by
    refine ⟨by unfold GridGraphHamiltonianCircuit.WellFormed; decide, ?_⟩
    rw [ht]
    refine ⟨by unfold HamiltonianPathUndirected.WellFormed; decide, fun v => ?_⟩
    rw [degree_eq]
    revert v
    decide
  have hf : ¬ HamiltonianPathUndirectedFeasible (toHamiltonianInstance apart) := by
    rw [ht]
    exact two_not_feasible
  exact ⟨hw, by simp [gridGraphMaxDegreeThreeHamiltonianPathDec, bitDecode_bitEncode, hf]⟩

/-- The nine sites of the `3 × 3` grid, row by row. -/
private abbrev grid3 : GridGraphHamiltonianCircuitInstance :=
  [((0, 0), (0, 0)), ((1, 0), (0, 0)), ((2, 0), (0, 0)), ((0, 0), (1, 0)),
    ((1, 0), (1, 0)), ((2, 0), (1, 0)), ((0, 0), (2, 0)), ((1, 0), (2, 0)), ((2, 0), (2, 0))]

open Classical in
/-- The `3 × 3` grid has the snake path through its rows, but its centre has four neighbours: the
decision problem rejects it. -/
example : HamiltonianPathUndirectedFeasible (toHamiltonianInstance grid3) ∧
    gridGraphMaxDegreeThreeHamiltonianPathDec (bitEncode grid3) = false := by
  have ht : toHamiltonianInstance grid3 = (9, [(0, 1), (0, 3), (1, 2), (1, 4), (2, 5), (3, 4), (3,
      6), (4, 5), (4, 7), (5, 8), (6, 7),
    (7, 8)]) := by decide
  have hw : ¬ WellFormed grid3 := by
    intro h
    have := h.2.2
    rw [ht] at this
    have h4 := this 4
    rw [degree_eq] at h4
    revert h4
    decide
  refine ⟨?_, by simp [gridGraphMaxDegreeThreeHamiltonianPathDec, bitDecode_bitEncode, hw]⟩
  rw [ht]
  exact ⟨[0, 1, 2, 5, 4, 3, 6, 7, 8], by decide, rfl, by decide, fun j h => by
      have hj : j < 8 := by simp at h; omega
      rw [graph_adj]
      interval_cases j <;> simp⟩

open Classical in
/-- The empty list of sites has the empty Hamiltonian path and no vertex of degree above three, but
the instance needs at least one site. -/
example : HamiltonianPathUndirectedFeasible (toHamiltonianInstance
    ([] : GridGraphHamiltonianCircuitInstance)) ∧
    ¬ WellFormed ([] : GridGraphHamiltonianCircuitInstance) := by
  have ht : toHamiltonianInstance ([] : GridGraphHamiltonianCircuitInstance) = (0, []) := by decide
  refine ⟨?_, fun h => absurd h.2.1 ?_⟩ <;> rw [ht]
  · exact ⟨[], by simp, rfl, fun v => v.elim0, fun j h => absurd h (by simp)⟩
  · exact fun h => absurd h.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : gridGraphMaxDegreeThreeHamiltonianPathDec [true] = false := by
  have h : bitDecode (α := GridGraphHamiltonianCircuitInstance) [true] = none := rfl
  simp [gridGraphMaxDegreeThreeHamiltonianPathDec, h]

end MetaMathlibExt.Complexity.NPComplete.GridGraphMaxDegreeThreeHamiltonianPath
