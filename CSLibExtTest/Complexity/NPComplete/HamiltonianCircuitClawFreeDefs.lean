/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitClawFreeDefs

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitClawFree

open SimpleGraph
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance Graph
  HamiltonianCycleUndirectedFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : HamiltonianCycleUndirectedInstance) :
    hamiltonianCircuitClawFreeDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [hamiltonianCircuitClawFreeDec, bitDecode_bitEncode]

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- The edge `0 - 1` with a third, isolated vertex `2`. -/
private abbrev edgeAndPoint : HamiltonianCycleUndirectedInstance := (3, [(0, 1)])

/-- The hexagon `0 - 1 - 2 - 3 - 4 - 5 - 0` with the chord `0 - 3`: vertex `0` and its
neighbours `1, 3, 5` form a claw. -/
private abbrev hexChord : HamiltonianCycleUndirectedInstance :=
  (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 3)])

/-- A graph on three vertices is claw-free: a claw needs four distinct vertices. -/
private theorem clawFree_of_three (E : List (ℕ × ℕ)) : (Graph (3, E)).IsClawFree := by
  rintro ⟨c, l₁, l₂, l₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃, -⟩
  have key : ∀ c l₁ l₂ l₃ : Fin 3,
      ¬ (c ≠ l₁ ∧ c ≠ l₂ ∧ c ≠ l₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃) := by decide
  exact key c l₁ l₂ l₃ ⟨h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩

/-- The triangle is well formed. -/
private theorem triangle_wellFormed : WellFormed triangle :=
  ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, clawFree_of_three _⟩

/-- The edge with an isolated vertex is well formed. -/
private theorem edgeAndPoint_wellFormed : WellFormed edgeAndPoint :=
  ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, clawFree_of_three _⟩

/-- The hexagon with a chord has a claw centred at `0`. -/
private theorem hexChord_not_clawFree : ¬ (Graph hexChord).IsClawFree := fun h =>
  h ⟨0, 1, 3, 5, by decide, by decide, by decide, by decide, by decide, by decide, by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩

/-- The triangle is feasible, with the Hamiltonian cycle `0, 1, 2, 0`. -/
private theorem triangle_feasible : HamiltonianCycleUndirectedFeasible triangle := by
  have h01 : (Graph triangle).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph triangle).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h20 : (Graph triangle).Adj 2 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨le_rfl, fun _ => ⟨0, .cons h01 (.cons h12 (.cons h20 .nil)), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

/-- The hexagon with a chord is feasible, with the Hamiltonian cycle around the hexagon. -/
private theorem hexChord_feasible : HamiltonianCycleUndirectedFeasible hexChord := by
  have h01 : (Graph hexChord).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph hexChord).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h23 : (Graph hexChord).Adj 2 3 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h34 : (Graph hexChord).Adj 3 4 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h45 : (Graph hexChord).Adj 4 5 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h50 : (Graph hexChord).Adj 5 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨by decide, fun _ => ⟨0, .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45
    (.cons h50 .nil))))), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

/-- A walk that starts at the isolated vertex `2` never leaves it. -/
private theorem edgeAndPoint_walk_stays {u v : Fin 3} (p : (Graph edgeAndPoint).Walk u v) :
    u = 2 → v = 2 := by
  induction p with
  | nil => exact id
  | cons h _ _ =>
    rintro rfl
    revert h
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The edge with an isolated vertex is not Hamiltonian: it is not connected. -/
private theorem edgeAndPoint_not_feasible : ¬ HamiltonianCycleUndirectedFeasible edgeAndPoint := by
  rintro ⟨-, h⟩
  obtain ⟨p⟩ := (h (by simp)).choose_spec.choose_spec.isHamiltonian.connected.preconnected 2 0
  exact absurd (edgeAndPoint_walk_stays p rfl) (by decide)

/-- The decision problem accepts the encoding of the triangle. -/
example : hamiltonianCircuitClawFreeDec (bitEncode triangle) = true := by
  simp [hamiltonianCircuitClawFreeDec, bitDecode_bitEncode, triangle_wellFormed, triangle_feasible]

/-- It rejects the encoding of a well-formed claw-free graph with no Hamiltonian cycle. -/
example : WellFormed edgeAndPoint ∧
    hamiltonianCircuitClawFreeDec (bitEncode edgeAndPoint) = false :=
  ⟨edgeAndPoint_wellFormed, by
    simp [hamiltonianCircuitClawFreeDec, bitDecode_bitEncode, edgeAndPoint_not_feasible]⟩

/-- It rejects the hexagon with a chord, which is Hamiltonian but has a claw: only well
formedness rejects it. -/
example : HamiltonianCycleUndirectedFeasible hexChord ∧
    hamiltonianCircuitClawFreeDec (bitEncode hexChord) = false := by
  have hw : ¬ WellFormed hexChord := fun h => hexChord_not_clawFree h.2
  exact ⟨hexChord_feasible, by simp [hamiltonianCircuitClawFreeDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the underlying HAMILTONIAN CIRCUIT instance has no vertex. -/
example : ¬ WellFormed (0, []) := fun h =>
  absurd h.1 (by unfold HamiltonianCycleUndirected.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : hamiltonianCircuitClawFreeDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitClawFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitClawFree
