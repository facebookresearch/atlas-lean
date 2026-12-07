/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitBipartiteDefs

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitBipartite

open SimpleGraph
open HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph HamiltonianCycleUndirectedFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : HamiltonianCycleUndirectedInstance) :
    hamiltonianCircuitBipartiteDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [hamiltonianCircuitBipartiteDec, bitDecode_bitEncode]

/-- The square `0 - 1 - 2 - 3 - 0`. -/
private abbrev square : HamiltonianCycleUndirectedInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)])

/-- The path `0 - 1 - 2` with a fourth, isolated vertex `3`. -/
private abbrev pathAndPoint : HamiltonianCycleUndirectedInstance := (4, [(0, 1), (1, 2)])

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- A graph on `Fin n` is bipartite when the parity of its vertices is a proper coloring. -/
private theorem isBipartite_of_parity {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∀ u v, G.Adj u v → (u : ℕ) % 2 ≠ (v : ℕ) % 2) : G.IsBipartite :=
  ⟨Coloring.mk (fun v => (⟨(v : ℕ) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))
    (fun {u v} huv heq => h u v huv (congrArg Fin.val heq))⟩

/-- The square is well formed: the parity coloring is proper. -/
private theorem square_wellFormed : WellFormed square := by
  refine ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, isBipartite_of_parity ?_⟩
  intro u v h
  fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The path with an isolated vertex is well formed: the parity coloring is proper. -/
private theorem pathAndPoint_wellFormed : WellFormed pathAndPoint := by
  refine ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, isBipartite_of_parity ?_⟩
  intro u v h
  fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The triangle is not bipartite: two colors cannot separate three pairwise adjacent
vertices. -/
private theorem triangle_not_bipartite : ¬ (Graph triangle).IsBipartite := by
  rintro ⟨c⟩
  have h01 := c.valid (show (Graph triangle).Adj 0 1 by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have h12 := c.valid (show (Graph triangle).Adj 1 2 by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have h02 := c.valid (show (Graph triangle).Adj 0 2 by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  generalize c 0 = a at h01 h02
  generalize c 1 = b at h01 h12
  generalize c 2 = d at h12 h02
  revert a b d
  decide

/-- The square is feasible, with the Hamiltonian cycle `0, 1, 2, 3, 0`. -/
private theorem square_feasible : HamiltonianCycleUndirectedFeasible square := by
  have h01 : (Graph square).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph square).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h23 : (Graph square).Adj 2 3 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h30 : (Graph square).Adj 3 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨by decide, fun _ => ⟨0, .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil))), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

/-- The triangle is feasible, with the Hamiltonian cycle `0, 1, 2, 0`. -/
private theorem triangle_feasible : HamiltonianCycleUndirectedFeasible triangle := by
  have h01 : (Graph triangle).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph triangle).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h20 : (Graph triangle).Adj 2 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨le_rfl, fun _ => ⟨0, .cons h01 (.cons h12 (.cons h20 .nil)), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

/-- A walk that starts at the isolated vertex `3` never leaves it. -/
private theorem pathAndPoint_walk_stays {u v : Fin 4} (p : (Graph pathAndPoint).Walk u v) :
    u = 3 → v = 3 := by
  induction p with
  | nil => exact id
  | cons h _ _ =>
    rintro rfl
    revert h
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The path with an isolated vertex is not Hamiltonian: it is not connected. -/
private theorem pathAndPoint_not_feasible : ¬ HamiltonianCycleUndirectedFeasible pathAndPoint := by
  rintro ⟨-, h⟩
  obtain ⟨p⟩ := (h (by simp)).choose_spec.choose_spec.isHamiltonian.connected.preconnected 3 0
  exact absurd (pathAndPoint_walk_stays p rfl) (by decide)

/-- The decision problem accepts the encoding of the square. -/
example : hamiltonianCircuitBipartiteDec (bitEncode square) = true := by
  simp [hamiltonianCircuitBipartiteDec, bitDecode_bitEncode, square_wellFormed, square_feasible]

/-- It rejects the encoding of a well-formed bipartite graph with no Hamiltonian cycle. -/
example : hamiltonianCircuitBipartiteDec (bitEncode pathAndPoint) = false := by
  simp [hamiltonianCircuitBipartiteDec, bitDecode_bitEncode, pathAndPoint_not_feasible]

/-- It rejects the triangle, which is Hamiltonian but not bipartite: only well formedness rejects
it. -/
example : HamiltonianCycleUndirectedFeasible triangle ∧
    hamiltonianCircuitBipartiteDec (bitEncode triangle) = false := by
  have hw : ¬ WellFormed triangle := fun h => triangle_not_bipartite h.2
  exact ⟨triangle_feasible, by simp [hamiltonianCircuitBipartiteDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the underlying HAMILTONIAN CIRCUIT instance has an edge listed twice. -/
example : ¬ WellFormed (4, [(0, 1), (0, 1)]) := fun h =>
  absurd h.1 (by unfold HamiltonianCycleUndirected.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : hamiltonianCircuitBipartiteDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitBipartite
