/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TriangularGridGraphHamiltonianCircuitDefs

namespace MetaMathlibExt.Complexity.NPComplete.TriangularGridGraphHamiltonianCircuit

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedFeasible)
open MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit
  (GridGraphHamiltonianCircuitInstance gridEdges)

/-- The site `(a, b)` with nonnegative coordinates. -/
private abbrev pt (a b : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) := ((a, 0), (b, 0))

/-- The sites `(0, 0)`, `(1, 0)`, `(0, 1)`: pairwise adjacent in the triangular lattice. -/
private abbrev tri : GridGraphHamiltonianCircuitInstance := [pt 0 0, pt 1 0, pt 0 1]

/-- In the triangular lattice `(1, 0)` and `(0, 1)` are adjacent (`1 - 1 + 1 = 1`), so the
three sites form a triangle. -/
private theorem tri_edges : triangularEdges tri = [(0, 1), (0, 2), (1, 2)] := by decide

/-- In the square grid the same sites form only a path. -/
example : gridEdges tri = [(0, 1), (0, 2)] := by decide

/-- The sites `(0, 0)` and `(1, 1)` are not adjacent: `1 + 1 + 1` is `3`. -/
example : triangularEdges [pt 0 0, pt 1 1] = [] := by decide

private theorem top_isHamiltonian : (⊤ : SimpleGraph (Fin 3)).IsHamiltonian :=
  (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simp)).2
    ⟨⟨⟨Fin.cast (Fintype.card_fin _), fun {a b} h => (SimpleGraph.top_adj _ _).2 fun e =>
      h.ne (Fin.cast_injective (Fintype.card_fin _) e)⟩, Fin.cast_injective (Fintype.card_fin _)⟩⟩

/-- The triangle of sites has a Hamiltonian cycle: accepted. -/
example : triangularGridGraphHamiltonianCircuitDec (bitEncode tri) = true := by
  have hw : GridGraphHamiltonianCircuit.WellFormed tri := by
    unfold GridGraphHamiltonianCircuit.WellFormed; decide
  have hf : HamiltonianCycleUndirectedFeasible (toHamiltonianInstance tri) := by
    show 3 ≤ 3 ∧ (Cslib.Complexity.Karp.edgeGraph 3 (triangularEdges tri)).IsHamiltonian
    rw [tri_edges]
    refine ⟨le_rfl, ?_⟩
    have : Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (0, 2), (1, 2)] = ⊤ := by
      ext u v
      simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
      fin_cases u <;> fin_cases v <;> decide
    rw [this]
    exact top_isHamiltonian
  simp [triangularGridGraphHamiltonianCircuitDec, bitDecode_bitEncode, hw, hf]

/-- Two adjacent sites form no cycle: a well-formed no-instance. -/
example : triangularGridGraphHamiltonianCircuitDec (bitEncode [pt 0 0, pt 1 0]) = false := by
  have hf : ¬ HamiltonianCycleUndirectedFeasible (toHamiltonianInstance [pt 0 0, pt 1 0]) :=
    fun h => absurd h.1 (by decide)
  simp [triangularGridGraphHamiltonianCircuitDec, bitDecode_bitEncode, hf]

/-- A repeated site is malformed. -/
example : ¬ GridGraphHamiltonianCircuit.WellFormed [pt 0 0, ((1, 1), (0, 0))] := by
  unfold GridGraphHamiltonianCircuit.WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : triangularGridGraphHamiltonianCircuitDec [true] = false := by
  have h : bitDecode (α := GridGraphHamiltonianCircuitInstance) [true] = none := rfl
  simp [triangularGridGraphHamiltonianCircuitDec, h]

end MetaMathlibExt.Complexity.NPComplete.TriangularGridGraphHamiltonianCircuit
