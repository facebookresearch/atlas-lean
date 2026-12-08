/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitGirthNineDefs

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitGirthNine

open SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : HamiltonianCycleUndirectedInstance) :
    hamiltonianCircuitGirthNineDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [hamiltonianCircuitGirthNineDec, bitDecode_bitEncode]

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- Three vertices and no edge. -/
private abbrev empty3 : HamiltonianCycleUndirectedInstance := (3, [])

/-- The closed walk `0, 1, 2, 0` around the triangle. -/
private def triangleWalk : (Graph triangle).Walk 0 0 :=
  .cons (v := 1) (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    (.cons (v := 2) (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
      (.cons (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) .nil))

/-- The walk `0, 1, 2, 0` is a Hamiltonian cycle. -/
private theorem triangleWalk_isHamiltonianCycle : triangleWalk.IsHamiltonianCycle := by
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp [triangleWalk]⟩
  simp [triangleWalk, Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

/-- The triangle is feasible, with the Hamiltonian cycle `0, 1, 2, 0`. -/
private theorem triangle_feasible : HamiltonianCycleUndirectedFeasible triangle :=
  ⟨le_rfl, fun _ => ⟨0, _, triangleWalk_isHamiltonianCycle⟩⟩

/-- The triangle has girth three, so it is malformed here. -/
private theorem triangle_not_wellFormed : ¬ WellFormed triangle := by
  rintro ⟨-, h⟩
  have h3 := triangleWalk_isHamiltonianCycle.isCycle.egirth_le_length
  have : (9 : ℕ∞) ≤ 3 := h.trans (by simpa [triangleWalk] using h3)
  exact absurd this (by decide)

/-- The graph with no edge is acyclic, so its girth is infinite. -/
private theorem empty3_egirth : (Graph empty3).egirth = ⊤ := by
  refine egirth_eq_top.2 fun v c hc => ?_
  cases c with
  | nil => exact hc.not_nil Walk.Nil.nil
  | cons h _ => simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h

/-- Three vertices and no edge are well formed: the girth condition holds vacuously. -/
private theorem empty3_wellFormed : WellFormed empty3 :=
  ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, by rw [empty3_egirth]; exact le_top⟩

/-- With no edge the graph is not connected, so it is not Hamiltonian. -/
private theorem empty3_not_feasible : ¬ HamiltonianCycleUndirectedFeasible empty3 := by
  rintro ⟨-, h⟩
  obtain ⟨p⟩ := (h (by simp)).choose_spec.choose_spec.isHamiltonian.connected.preconnected 0 1
  cases p with
  | cons h _ => simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h

/-- The decision problem rejects the encoding of a well-formed graph with no Hamiltonian
cycle. -/
example : hamiltonianCircuitGirthNineDec (bitEncode empty3) = false := by
  simp [hamiltonianCircuitGirthNineDec, bitDecode_bitEncode, empty3_not_feasible]

/-- It rejects the triangle, which is Hamiltonian but has girth three: only the girth condition
rejects it. -/
example : HamiltonianCycleUndirected.WellFormed triangle ∧
    HamiltonianCycleUndirectedFeasible triangle ∧
    hamiltonianCircuitGirthNineDec (bitEncode triangle) = false :=
  ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, triangle_feasible,
    by simp [hamiltonianCircuitGirthNineDec, bitDecode_bitEncode, triangle_not_wellFormed]⟩

/-- Malformed: the underlying HAMILTONIAN CIRCUIT instance has an endpoint outside the
vertices. -/
example : ¬ WellFormed (3, [(0, 3)]) := fun h =>
  absurd h.1 (by unfold HamiltonianCycleUndirected.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : hamiltonianCircuitGirthNineDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitGirthNineDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitGirthNine
