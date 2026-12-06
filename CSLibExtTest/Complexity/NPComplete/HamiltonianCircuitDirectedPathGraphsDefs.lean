/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitDirectedPathGraphsDefs

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitDirectedPathGraphs

open SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph HamiltonianCycleUndirectedFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : HamiltonianCycleUndirectedInstance) :
    hamiltonianCircuitDirectedPathGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [hamiltonianCircuitDirectedPathGraphsDec, bitDecode_bitEncode]

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- The triangle on `0, 1, 2` with a fourth, isolated vertex `3`. -/
private abbrev triangleAndPoint : HamiltonianCycleUndirectedInstance :=
  (4, [(0, 1), (1, 2), (2, 0)])

/-- The triangle with its first edge listed twice. -/
private abbrev triangleRepeated : HamiltonianCycleUndirectedInstance :=
  (3, [(0, 1), (0, 1), (1, 2), (2, 0)])

/-- A graph with at most one vertex is a tree when it has one. -/
private theorem isTree_one : (⊥ : SimpleGraph (Fin 1)).IsTree :=
  ⟨Connected.mk (fun u v => by rw [Subsingleton.elim u v]), isAcyclic_bot⟩

/-- The complete graph on two vertices is a tree: a cycle needs three distinct vertices. -/
private theorem isTree_two : (⊤ : SimpleGraph (Fin 2)).IsTree := by
  refine ⟨Connected.mk (fun u v => ?_), fun v c hc => ?_⟩
  · by_cases h : u = v
    · rw [h]
    · exact (top_adj u v |>.2 h).reachable
  · have h3 := hc.three_le_length
    have hlen := hc.support_nodup.length_le_card
    simp at hlen h3
    omega

/-- Every vertex of the triangle gets the one-vertex path `{0}` of the one-vertex tree, so any two
of them are adjacent: the triangle is a directed path graph. -/
private theorem triangle_isDirectedPathGraph (E : List (ℕ × ℕ))
    (hE : ∀ u v : Fin 3, u ≠ v → (Graph (3, E)).Adj u v) : IsDirectedPathGraph (Graph (3, E)) := by
  refine ⟨1, ⊥, fun _ _ => False, isTree_one, ⟨fun _ _ h => h.elim, fun _ _ h => h.elim⟩,
    fun _ => {0}, fun _ => ⟨0, 0, .nil, by simp, by simp, by simp⟩, fun u v huv => ?_⟩
  simp [hE u v huv]

/-- Each triangle vertex gets the path `{0}` and the isolated vertex the path `{1}` of the
two-vertex tree, oriented from `0` to `1`. -/
private theorem triangleAndPoint_isDirectedPathGraph :
    IsDirectedPathGraph (Graph triangleAndPoint) := by
  refine ⟨2, ⊤, fun a b => a = 0 ∧ b = 1, isTree_two, ⟨fun a b h => by simp [h.1, h.2], ?_⟩,
    fun v => if v = 3 then {1} else {0}, fun v => ?_, fun u v huv => ?_⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  · by_cases hv : v = 3
    · exact ⟨1, 1, .nil, by simp, by simp, by simp [hv]⟩
    · exact ⟨0, 0, .nil, by simp, by simp, by simp [hv]⟩
  · fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The triangle is well formed. -/
private theorem triangle_wellFormed : WellFormed triangle := by
  refine ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide,
    triangle_isDirectedPathGraph _ fun u v huv => ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The triangle with an isolated vertex is well formed. -/
private theorem triangleAndPoint_wellFormed : WellFormed triangleAndPoint :=
  ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, triangleAndPoint_isDirectedPathGraph⟩

/-- The walk `0, 1, 2, 0` is a Hamiltonian cycle of a graph containing the triangle's edges. -/
private theorem triangle_feasible_of (E : List (ℕ × ℕ)) (h01 : (Graph (3, E)).Adj 0 1)
    (h12 : (Graph (3, E)).Adj 1 2) (h20 : (Graph (3, E)).Adj 2 0) :
    HamiltonianCycleUndirectedFeasible (3, E) := by
  refine ⟨le_rfl, fun _ => ⟨0, .cons h01 (.cons h12 (.cons h20 .nil)), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

/-- The triangle is feasible, with the Hamiltonian cycle `0, 1, 2, 0`. -/
private theorem triangle_feasible : HamiltonianCycleUndirectedFeasible triangle :=
  triangle_feasible_of _ (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])

/-- A walk that starts at the isolated vertex `3` never leaves it. -/
private theorem triangleAndPoint_walk_stays {u v : Fin 4} (p : (Graph triangleAndPoint).Walk u v) :
    u = 3 → v = 3 := by
  induction p with
  | nil => exact id
  | cons h _ _ =>
    rintro rfl
    revert h
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The triangle with an isolated vertex is not Hamiltonian: it is not connected. -/
private theorem triangleAndPoint_not_feasible :
    ¬ HamiltonianCycleUndirectedFeasible triangleAndPoint := by
  rintro ⟨-, h⟩
  obtain ⟨p⟩ := (h (by simp)).choose_spec.choose_spec.isHamiltonian.connected.preconnected 3 0
  exact absurd (triangleAndPoint_walk_stays p rfl) (by decide)

/-- The decision problem accepts the encoding of the triangle. -/
example : hamiltonianCircuitDirectedPathGraphsDec (bitEncode triangle) = true := by
  simp [hamiltonianCircuitDirectedPathGraphsDec, bitDecode_bitEncode, triangle_wellFormed,
    triangle_feasible]

/-- It rejects the encoding of a well-formed directed path graph with no Hamiltonian cycle. -/
example : WellFormed triangleAndPoint ∧
    hamiltonianCircuitDirectedPathGraphsDec (bitEncode triangleAndPoint) = false :=
  ⟨triangleAndPoint_wellFormed, by
    simp [hamiltonianCircuitDirectedPathGraphsDec, bitDecode_bitEncode,
      triangleAndPoint_not_feasible]⟩

/-- It rejects a malformed encoding of a Hamiltonian directed path graph: the triangle with an
edge listed twice has the triangle's graph, and only the edge-list check rejects it. -/
example : IsDirectedPathGraph (Graph triangleRepeated) ∧
    HamiltonianCycleUndirectedFeasible triangleRepeated ∧
    hamiltonianCircuitDirectedPathGraphsDec (bitEncode triangleRepeated) = false := by
  have hw : ¬ WellFormed triangleRepeated := fun h =>
    absurd h.1 (by unfold HamiltonianCycleUndirected.WellFormed; decide)
  refine ⟨triangle_isDirectedPathGraph _ fun u v huv => ?_,
    triangle_feasible_of _ (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
      (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
      (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]),
    by simp [hamiltonianCircuitDirectedPathGraphsDec, bitDecode_bitEncode, hw]⟩
  fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- A lone continuation bit is a truncated instance encoding. -/
example : hamiltonianCircuitDirectedPathGraphsDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitDirectedPathGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitDirectedPathGraphs
