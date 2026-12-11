/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPerfectDefs

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPerfect

open SimpleGraph
open HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph HamiltonianCycleUndirectedFeasible)
open MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted (IsPerfect)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : HamiltonianCycleUndirectedInstance) :
    hamiltonianCircuitPerfectDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [hamiltonianCircuitPerfectDec, bitDecode_bitEncode]

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- Three vertices and no edge. -/
private abbrev empty3 : HamiltonianCycleUndirectedInstance := (3, [])

/-- A complete graph is perfect: each induced subgraph is complete, with chromatic number and
clique number both its number of vertices. -/
private theorem perfect_of_complete {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∀ u v, u ≠ v → G.Adj u v) : IsPerfect G := by
  intro s
  have hs : G.induce s = ⊤ := by
    ext u v
    exact ⟨fun h' => (G.induce s).ne_of_adj h', fun huv => h _ _ fun e => huv (Subtype.ext e)⟩
  rw [hs, chromaticNumber_top_eq_enat_card, cliqueNum_top]
  simp

/-- A graph with no edge is perfect: each nonempty induced subgraph has chromatic number and
clique number one, and the empty one has both zero. -/
private theorem perfect_of_edgeless {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∀ u v, ¬ G.Adj u v) : IsPerfect G := by
  intro s
  rcases isEmpty_or_nonempty s with hs | hs
  · have : G.induce s = ⊤ := by
      ext u
      exact isEmptyElim u
    rw [this, chromaticNumber_top_eq_enat_card, cliqueNum_top]
    simpa using Set.isEmpty_coe_sort.1 hs
  · have : G.induce s = ⊥ := by
      ext u v
      exact ⟨fun h' => h _ _ h', fun h' => h'.elim⟩
    rw [this, chromaticNumber_bot, cliqueNum_bot]
    rfl

/-- The triangle is well formed: it is complete, hence perfect. -/
private theorem triangle_wellFormed : WellFormed triangle := by
  refine ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, perfect_of_complete ?_⟩
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- Three vertices and no edge are well formed: the graph is edgeless, hence perfect. -/
private theorem empty3_wellFormed : WellFormed empty3 :=
  ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide,
    perfect_of_edgeless fun u v => by simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩

/-- `triangle` is feasible, with the Hamiltonian cycle `0, 1, 2, 0`. -/
private theorem triangle_feasible : HamiltonianCycleUndirectedFeasible triangle := by
  have h01 : (Graph triangle).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph triangle).Adj 1 2 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h20 : (Graph triangle).Adj 2 0 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨le_rfl, fun _ => ⟨0, .cons h01 (.cons h12 (.cons h20 .nil)), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

/-- With no edge the graph is not connected, so it is not Hamiltonian. -/
private theorem empty3_not_feasible : ¬ HamiltonianCycleUndirectedFeasible empty3 := by
  rintro ⟨-, h⟩
  obtain ⟨p⟩ := (h (by simp)).choose_spec.choose_spec.isHamiltonian.connected.preconnected 0 1
  cases p with
  | cons h _ => simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h

/-- The decision problem accepts the encoding of the triangle. -/
example : hamiltonianCircuitPerfectDec (bitEncode triangle) = true := by
  simp [hamiltonianCircuitPerfectDec, bitDecode_bitEncode, triangle_wellFormed, triangle_feasible]

/-- It rejects the encoding of a well-formed perfect graph with no Hamiltonian cycle. -/
example : WellFormed empty3 ∧ hamiltonianCircuitPerfectDec (bitEncode empty3) = false :=
  ⟨empty3_wellFormed, by
    simp [hamiltonianCircuitPerfectDec, bitDecode_bitEncode, empty3_not_feasible]⟩

/-- It rejects a malformed encoding of a Hamiltonian perfect graph: the triangle with an edge
listed twice has the triangle's graph, and only the edge-list check rejects it. -/
example : IsPerfect (Graph (3, [(0, 1), (0, 1), (1, 2), (2, 0)])) ∧
    hamiltonianCircuitPerfectDec (bitEncode ((3, [(0, 1), (0, 1), (1, 2), (2, 0)]) :
      HamiltonianCycleUndirectedInstance)) = false := by
  have hw : ¬ WellFormed (3, [(0, 1), (0, 1), (1, 2), (2, 0)]) := fun h =>
    absurd h.1 (by unfold HamiltonianCycleUndirected.WellFormed; decide)
  refine ⟨perfect_of_complete fun u v huv => ?_,
    by simp [hamiltonianCircuitPerfectDec, bitDecode_bitEncode, hw]⟩
  fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- A lone continuation bit is a truncated instance encoding. -/
example : hamiltonianCircuitPerfectDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitPerfectDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPerfect
