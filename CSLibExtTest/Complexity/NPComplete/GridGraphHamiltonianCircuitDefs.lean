/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GridGraphHamiltonianCircuitDefs

namespace MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected (Graph)
open SimpleGraph

/-- The site `(x, y)` with nonnegative coordinates. -/
private abbrev pt (x y : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) := ((x, 0), (y, 0))

/-- The unit square: the sites `(0, 0)`, `(1, 0)`, `(1, 1)`, `(0, 1)`. -/
private abbrev square : GridGraphHamiltonianCircuitInstance := [pt 0 0, pt 1 0, pt 1 1, pt 0 1]

/-- Edges join list positions whose sites are at distance `1`, in increasing order: of the sites
`(0, 0)`, `(1, 0)`, `(3, 0)` only the first two are adjacent. -/
example : gridEdges [pt 0 0, pt 1 0, pt 3 0] = [(0, 1)] := by decide

/-- The unit square gives the 4-cycle `0 - 1 - 2 - 3 - 0`. -/
private theorem square_edges : gridEdges square = [(0, 1), (0, 3), (1, 2), (2, 3)] := by decide

/-- A coordinate `a - b` may be written with different pairs: `(1, 1)` is `0`, so the second
entry repeats the site `(0, 0)` and the instance is malformed. -/
example : ¬ WellFormed [pt 0 0, ((1, 1), (0, 0))] := by
  unfold WellFormed; decide

/-- A repeated site is a separate vertex, not adjacent to its copy. -/
example : gridEdges [pt 0 0, ((1, 1), (0, 0))] = [] := by decide

/-- The unit square has the Hamiltonian cycle `0, 1, 2, 3, 0`: accepted. -/
example : gridGraphHamiltonianCircuitDec (bitEncode square) = true := by
  have hw : WellFormed square := by unfold WellFormed; decide
  have hadj : ∀ u v : Fin 4,
      (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (0, 3), (1, 2), (2, 3)]).Adj u v ↔ u ≠ v ∧
        (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (0, 3), (1, 2), (2, 3)] ∨
          ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (0, 3), (1, 2), (2, 3)]) :=
    fun u v => SimpleGraph.fromRel_adj _ _ _
  have hf : HamiltonianCycleUndirected.HamiltonianCycleUndirectedFeasible
      (toHamiltonianInstance square) := by
    show 3 ≤ 4 ∧ (Cslib.Complexity.Karp.edgeGraph 4 (gridEdges square)).IsHamiltonian
    rw [square_edges]
    refine ⟨by decide, fun _ => ⟨0, .cons ((hadj 0 1).2 (by decide)) (.cons ((hadj 1 2).2
      (by decide)) (.cons ((hadj 2 3).2 (by decide)) (.cons ((hadj 3 0).2 (by decide))
      .nil))), ?_⟩⟩
    refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, ?_⟩
    · simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]
    · simp
  simp [gridGraphHamiltonianCircuitDec, bitDecode_bitEncode, hw, hf]

/-- Two adjacent sites form no cycle: a well-formed no-instance. -/
example : WellFormed [pt 0 0, pt 1 0] ∧
    gridGraphHamiltonianCircuitDec (bitEncode [pt 0 0, pt 1 0]) = false := by
  have hw : WellFormed [pt 0 0, pt 1 0] := by unfold WellFormed; decide
  have hf : ¬ HamiltonianCycleUndirected.HamiltonianCycleUndirectedFeasible
      (toHamiltonianInstance [pt 0 0, pt 1 0]) := fun h => absurd h.1 (by decide)
  exact ⟨hw, by simp [gridGraphHamiltonianCircuitDec, bitDecode_bitEncode, hf]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : gridGraphHamiltonianCircuitDec [true] = false := by
  have h : bitDecode (α := GridGraphHamiltonianCircuitInstance) [true] = none := rfl
  simp [gridGraphHamiltonianCircuitDec, h]

end MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit
