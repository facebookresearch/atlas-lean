/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitStronglyChordalSplitDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitStronglyChordalSplit

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
open StronglyChordalSplitHamiltonianPath (IsStronglyChordal HasOddChord)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HamiltonianCycleUndirectedInstance) :
    hamiltonianCircuitStronglyChordalSplitDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [hamiltonianCircuitStronglyChordalSplitDec, bitDecode_bitEncode]

private theorem adj_iff (i : HamiltonianCycleUndirectedInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

private instance (i : HamiltonianCycleUndirectedInstance) : DecidableRel (Graph i).Adj :=
  fun u v => decidable_of_iff _ (adj_iff i u v).symm

/-- The triangle on `0, 1, 2`. -/
private abbrev k3 : HamiltonianCycleUndirectedInstance :=
  (3, [(0, 1), (1, 2), (0, 2)])

/-- The path `0 - 1 - 2`. -/
private abbrev p3 : HamiltonianCycleUndirectedInstance :=
  (3, [(0, 1), (1, 2)])

/-- The 3-sun: the triangle `0, 1, 2` with vertex `3` on `0, 1`, vertex `4` on `1, 2` and vertex
`5` on `2, 0`. -/
private abbrev sun : HamiltonianCycleUndirectedInstance :=
  (6, [(0, 1), (1, 2), (0, 2), (0, 3), (1, 3), (1, 4), (2, 4), (0, 5), (2, 5)])

private theorem k3_graph : Graph k3 = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The cycle `0, 1, 2, 0` visits every vertex of the triangle once. -/
private theorem k3_hamiltonian : (Graph k3).IsHamiltonian := by
  rw [k3_graph]
  exact (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simp)).2
    ⟨⟨⟨Fin.cast (Fintype.card_fin _), fun {a b} h => (SimpleGraph.top_adj _ _).2 fun e =>
      h.ne (Fin.cast_injective (Fintype.card_fin _) e)⟩, Fin.cast_injective (Fintype.card_fin _)⟩⟩

/-- The edge `{0, 1}` of the path is a bridge, so the path is not Hamiltonian. -/
private theorem p3_not_hamiltonian : ¬ (Graph p3).IsHamiltonian := by
  have hadj : ∀ u v : Fin 3, (Graph p3).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2)] ∨ ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2)]) :=
    fun u v => SimpleGraph.fromRel_adj _ _ _
  apply SimpleGraph.IsBridge.not_isHamiltonian (e := s(0, 1))
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  obtain ⟨d, -, h0, h1⟩ := p.exists_boundary_dart {0} rfl (by simp)
  have hd := d.adj
  rw [Set.mem_singleton_iff] at h0
  rw [h0] at hd
  revert hd h1
  generalize d.snd = w
  intro h1 hd
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, hadj] at hd
  fin_cases w <;> simp_all

/-- A clique `C` whose complement is independent makes a split graph. -/
private theorem split_of (i : HamiltonianCycleUndirectedInstance) (C : Finset (Fin i.1))
    (h1 : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → (Graph i).Adj u v)
    (h2 : ∀ u ∉ C, ∀ v ∉ C, u ≠ v → ¬ (Graph i).Adj u v) :
    DominatingSetSplitGraphs.IsSplitGraph (Graph i) :=
  ⟨C, fun u hu v hv huv => h1 u hu v hv huv,
    fun u hu v hv huv => h2 u (by simpa using hu) v (by simpa using hv) huv⟩

/-- On three vertices there is no induced cycle of length `4` or more and no cycle of length `6`
or more, so every such graph is strongly chordal. -/
private theorem stronglyChordal_three (i : HamiltonianCycleUndirectedInstance) (h : i.1 = 3) :
    IsStronglyChordal (Graph i) := by
  refine ⟨fun k hk ⟨f⟩ => ?_, fun v c hc _ h6 => ?_⟩
  · have := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at this
    omega
  · have hl := hc.support_nodup.length_le_card
    rw [List.length_tail, SimpleGraph.Walk.length_support, Fintype.card_fin] at hl
    omega

/-- The cycle `3, 0, 5, 2, 4, 1, 3` through all six vertices of the sun. -/
private abbrev sunCycle : (Graph sun).Walk 3 3 :=
  .cons (v := 0) (by decide) <| .cons (v := 5) (by decide) <| .cons (v := 2) (by decide) <|
    .cons (v := 4) (by decide) <| .cons (v := 1) (by decide) <| .cons (by decide) .nil

private theorem sunCycle_isCycle : sunCycle.IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
  exact ⟨by decide, by simp, by decide⟩

/-- The decision problem accepts the triangle: a split graph, strongly chordal, and
Hamiltonian. -/
example : hamiltonianCircuitStronglyChordalSplitDec (bitEncode k3) = true := by
  have hw : WellFormed k3 :=
    ⟨⟨by unfold HamiltonianCycleUndirected.WellFormed; decide,
      split_of k3 Finset.univ (by decide) (by decide)⟩, stronglyChordal_three k3 rfl⟩
  have hf : HamiltonianCycleUndirectedFeasible k3 := ⟨le_rfl, k3_hamiltonian⟩
  simp [hamiltonianCircuitStronglyChordalSplitDec, bitDecode_bitEncode, hw, hf]

/-- The path `0 - 1 - 2` is a strongly chordal split graph (clique `{0, 1}`), but its edge
`0 - 1` is a bridge, so it has no Hamiltonian cycle: the decision problem rejects it. -/
example : hamiltonianCircuitStronglyChordalSplitDec (bitEncode p3) = false := by
  have hw : WellFormed p3 :=
    ⟨⟨by unfold HamiltonianCycleUndirected.WellFormed; decide,
      split_of p3 {0, 1} (by decide) (by decide)⟩, stronglyChordal_three p3 rfl⟩
  have hf : ¬ HamiltonianCycleUndirectedFeasible p3 := fun h => p3_not_hamiltonian h.2
  simp [hamiltonianCircuitStronglyChordalSplitDec, bitDecode_bitEncode, hw, hf]

/-- The 3-sun is a split graph (clique `{0, 1, 2}`) with the Hamiltonian cycle `3, 0, 5, 2, 4,
1, 3`, but that cycle has even length `6` and none of its three odd chords (`3 - 2`, `0 - 4`,
`5 - 1`) is an edge, so the sun is not strongly chordal: the problem rejects it. -/
example : HamiltonianCircuitSplitGraphs.WellFormed sun ∧ HamiltonianCycleUndirectedFeasible sun ∧
    hamiltonianCircuitStronglyChordalSplitDec (bitEncode sun) = false := by
  have hsplit : HamiltonianCircuitSplitGraphs.WellFormed sun :=
    ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide,
      split_of sun {0, 1, 2} (by decide) (by decide)⟩
  have hham : (Graph sun).IsHamiltonian := fun _ =>
    ⟨3, sunCycle, SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
      ⟨sunCycle_isCycle, rfl⟩⟩
  have hw : ¬ WellFormed sun := by
    rintro ⟨-, -, h⟩
    obtain ⟨i, j, hij, hj, -, h3, h6, hadj⟩ := h 3 sunCycle sunCycle_isCycle (by decide) le_rfl
    have hl : sunCycle.length = 6 := rfl
    rw [hl] at hj h6
    have hj' : j = i + 3 := by omega
    subst hj'
    have hi : i < 3 := by omega
    interval_cases i <;> revert hadj <;> decide
  exact ⟨hsplit, ⟨by decide, hham⟩,
    by simp [hamiltonianCircuitStronglyChordalSplitDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : hamiltonianCircuitStronglyChordalSplitDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitStronglyChordalSplitDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitStronglyChordalSplit
