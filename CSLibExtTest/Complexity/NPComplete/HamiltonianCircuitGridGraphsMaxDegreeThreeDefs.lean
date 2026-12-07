/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitGridGraphsMaxDegreeThreeDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitGridGraphsMaxDegreeThree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit
  (GridGraphHamiltonianCircuitInstance toHamiltonianInstance)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GridGraphHamiltonianCircuitInstance) :
    hamiltonianCircuitGridGraphsMaxDegreeThreeDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible (toHamiltonianInstance i) := by
  simp [hamiltonianCircuitGridGraphsMaxDegreeThreeDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : HamiltonianCycleUndirectedInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The degree of a vertex counts the other vertices listed with it in either orientation. -/
private theorem degree_eq (i : HamiltonianCycleUndirectedInstance) (v : Fin i.1)
    [Fintype ((Graph i).neighborSet v)] :
    (Graph i).degree v = (Finset.univ.filter fun w : Fin i.1 =>
      v ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ i.2 ∨ ((w : ℕ), (v : ℕ)) ∈ i.2)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [graph_adj]

/-- The four sites of the unit square, in the order `(0, 0)`, `(1, 0)`, `(0, 1)`, `(1, 1)`. -/
private abbrev square : GridGraphHamiltonianCircuitInstance :=
  [((0, 0), (0, 0)), ((1, 0), (0, 0)), ((0, 0), (1, 0)), ((1, 0), (1, 0))]

/-- The grid graph of the square. -/
private abbrev squareGraph : HamiltonianCycleUndirectedInstance := (4, [(0, 1), (0, 2), (1, 3),
    (2, 3)])

/-- The square is its own Hamiltonian cycle `(0, 0)`, `(1, 0)`, `(1, 1)`, `(0, 1)`. -/
private theorem squareGraph_isHamiltonian : (Graph squareGraph).IsHamiltonian := by
  let : DecidableRel (Graph squareGraph).Adj := fun u v =>
    decidable_of_iff _ (graph_adj squareGraph u v).symm
  have a : ∀ u v : Fin 4, (u, v) ∈ ([(0, 1), (1, 3), (3, 2), (2, 0)] : List (Fin 4 × Fin 4)) →
      (Graph squareGraph).Adj u v := by decide
  refine fun _ => ⟨0, (.cons (a 0 1 (by decide)) (.cons (a 1 3 (by decide))
    (.cons (a 3 2 (by decide)) (.cons (a 2 0 (by decide)) .nil)))), ?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
    simp
  · intro v
    fin_cases v <;> rfl

open Classical in
/-- Every site of the square has two neighbours and the square is a cycle: the decision problem
accepts. -/
example : hamiltonianCircuitGridGraphsMaxDegreeThreeDec (bitEncode square) = true := by
  have ht : toHamiltonianInstance square = squareGraph := by decide
  have hw : WellFormed square := by
    refine ⟨by unfold GridGraphHamiltonianCircuit.WellFormed; decide, ?_⟩
    rw [ht]
    intro v
    rw [degree_eq]
    revert v
    decide
  have hf : HamiltonianCycleUndirectedFeasible (toHamiltonianInstance square) := by
    rw [ht]
    exact ⟨by decide, squareGraph_isHamiltonian⟩
  simp [hamiltonianCircuitGridGraphsMaxDegreeThreeDec, bitDecode_bitEncode, hw, hf]

/-- The three sites `(0, 0)`, `(1, 0)`, `(2, 0)` in a row. -/
private abbrev row : GridGraphHamiltonianCircuitInstance := [((0, 0), (0, 0)), ((1, 0), (0, 0)),
    ((2, 0), (0, 0))]

/-- The path `0 - 1 - 2`. -/
private abbrev path : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2)])

/-- The edge `{0, 1}` of the path is a bridge, so the path has no Hamiltonian cycle. -/
private theorem path_not_feasible : ¬ HamiltonianCycleUndirectedFeasible path := by
  rintro ⟨-, h⟩
  apply SimpleGraph.IsBridge.not_isHamiltonian (e := s(0, 1)) _ h
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  obtain ⟨d, -, h0, h1⟩ := p.exists_boundary_dart {0} rfl (by simp)
  have hd := d.adj
  rw [Set.mem_singleton_iff] at h0
  rw [h0] at hd
  revert hd h1
  generalize d.snd = w
  intro h1 hd
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, graph_adj] at hd
  fin_cases w <;> simp_all

open Classical in
/-- Three sites in a row form a path, which has no Hamiltonian cycle: the decision problem
rejects. -/
example : WellFormed row ∧
    hamiltonianCircuitGridGraphsMaxDegreeThreeDec (bitEncode row) = false := by
  have ht : toHamiltonianInstance row = path := by decide
  have hw : WellFormed row := by
    refine ⟨by unfold GridGraphHamiltonianCircuit.WellFormed; decide, ?_⟩
    rw [ht]
    intro v
    rw [degree_eq]
    revert v
    decide
  have hf : ¬ HamiltonianCycleUndirectedFeasible (toHamiltonianInstance row) := by
    rw [ht]
    exact path_not_feasible
  exact ⟨hw, by simp [hamiltonianCircuitGridGraphsMaxDegreeThreeDec, bitDecode_bitEncode, hf]⟩

/-- The twelve sites of the `4 × 3` grid, row by row. -/
private abbrev grid43 : GridGraphHamiltonianCircuitInstance :=
  [((0, 0), (0, 0)), ((1, 0), (0, 0)), ((2, 0), (0, 0)), ((3, 0), (0, 0)), ((0, 0), (1, 0)),
    ((1, 0), (1, 0)), ((2, 0), (1, 0)), ((3, 0), (1, 0)), ((0, 0), (2, 0)), ((1, 0), (2, 0)),
    ((2, 0), (2, 0)), ((3, 0), (2, 0))]

/-- The grid graph of the `4 × 3` grid. -/
private abbrev grid43Graph : HamiltonianCycleUndirectedInstance :=
  (12, [(0, 1), (0, 4), (1, 2), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 8), (5, 6), (5, 9),
    (6, 7), (6, 10), (7, 11), (8, 9), (9, 10), (10, 11)])

/-- The `4 × 3` grid has a Hamiltonian cycle that weaves through its middle row. -/
private theorem grid43Graph_isHamiltonian : (Graph grid43Graph).IsHamiltonian := by
  let : DecidableRel (Graph grid43Graph).Adj := fun u v =>
    decidable_of_iff _ (graph_adj grid43Graph u v).symm
  have a : ∀ u v : Fin 12, (u, v) ∈ ([(0, 1), (1, 2), (2, 3), (3, 7), (7, 11), (11, 10), (10, 6),
      (6, 5), (5, 9), (9, 8), (8, 4), (4, 0)] : List (Fin 12 × Fin 12)) →
      (Graph grid43Graph).Adj u v := by decide
  refine fun _ => ⟨0, (.cons (a 0 1 (by decide)) (.cons (a 1 2 (by decide))
    (.cons (a 2 3 (by decide)) (.cons (a 3 7 (by decide)) (.cons (a 7 11 (by decide))
    (.cons (a 11 10 (by decide)) (.cons (a 10 6 (by decide)) (.cons (a 6 5 (by decide))
    (.cons (a 5 9 (by decide)) (.cons (a 9 8 (by decide)) (.cons (a 8 4 (by decide))
    (.cons (a 4 0 (by decide)) .nil)))))))))))), ?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
    simp
  · intro v
    fin_cases v <;> rfl

open Classical in
/-- The `4 × 3` grid has distinct sites and a Hamiltonian cycle, but its inner sites have four
neighbours: the decision problem rejects it. -/
example : GridGraphHamiltonianCircuit.WellFormed grid43 ∧
    HamiltonianCycleUndirectedFeasible (toHamiltonianInstance grid43) ∧
    hamiltonianCircuitGridGraphsMaxDegreeThreeDec (bitEncode grid43) = false := by
  have ht : toHamiltonianInstance grid43 = grid43Graph := by decide
  have hw : ¬ WellFormed grid43 := by
    intro h
    have h5 := h.2
    rw [ht] at h5
    have := h5 5
    rw [degree_eq] at this
    revert this
    decide
  refine ⟨by unfold GridGraphHamiltonianCircuit.WellFormed; decide, ?_,
    by simp [hamiltonianCircuitGridGraphsMaxDegreeThreeDec, bitDecode_bitEncode, hw]⟩
  rw [ht]
  exact ⟨by decide, grid43Graph_isHamiltonian⟩

open Classical in
/-- A single site is well formed, but a Hamiltonian circuit needs at least three vertices: the
decision problem rejects it. -/
example : WellFormed ([((0, 0), (0, 0))] : GridGraphHamiltonianCircuitInstance) ∧
    hamiltonianCircuitGridGraphsMaxDegreeThreeDec (bitEncode ([((0, 0), (0,
        0))] : GridGraphHamiltonianCircuitInstance)) = false := by
  have ht : toHamiltonianInstance ([((0, 0), (0, 0))] : GridGraphHamiltonianCircuitInstance) = (1,
      []) := by decide
  have hw : WellFormed ([((0, 0), (0, 0))] : GridGraphHamiltonianCircuitInstance) := by
    refine ⟨by unfold GridGraphHamiltonianCircuit.WellFormed; decide, ?_⟩
    rw [ht]
    intro v
    rw [degree_eq]
    revert v
    decide
  have hf : ¬ HamiltonianCycleUndirectedFeasible (toHamiltonianInstance ([((0, 0), (0,
      0))] : GridGraphHamiltonianCircuitInstance)) := by
    rw [ht]
    exact fun h => absurd h.1 (by decide)
  exact ⟨hw, by simp [hamiltonianCircuitGridGraphsMaxDegreeThreeDec, bitDecode_bitEncode, hf]⟩

/-- The site `(0, 0)` listed twice is malformed. -/
example : ¬ WellFormed ([((0, 0), (0, 0)), ((1, 1), (0,
    0))] : GridGraphHamiltonianCircuitInstance) := fun h =>
  absurd h.1 (by unfold GridGraphHamiltonianCircuit.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : hamiltonianCircuitGridGraphsMaxDegreeThreeDec [true] = false := by
  have h : bitDecode (α := GridGraphHamiltonianCircuitInstance) [true] = none := rfl
  simp [hamiltonianCircuitGridGraphsMaxDegreeThreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitGridGraphsMaxDegreeThree
