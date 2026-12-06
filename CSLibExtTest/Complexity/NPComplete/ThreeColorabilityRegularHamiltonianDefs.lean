/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonianDefs

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonian

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open GraphColoring (GraphColoringInstance Graph GraphColoringFeasible)

/-- The triangle on `0, 1, 2` with three colors. -/
private abbrev triangle : GraphColoringInstance := (3, [(0, 1), (1, 2), (0, 2)], 3)

/-- The complete graph `K_4` with three colors. -/
private abbrev k4 : GraphColoringInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 3)

private theorem triangle_graph : Graph triangle = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

private theorem k4_graph : Graph k4 = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The triangle is 2-regular and Hamiltonian (the cycle `0, 1, 2, 0`). -/
private theorem triangle_wellFormed : WellFormed 2 triangle := by
  refine ⟨by unfold GraphColoring.WellFormed; decide, rfl, ?_, ?_⟩
  · rw [triangle_graph]
    have h := SimpleGraph.IsRegularOfDegree.top (V := Fin 3)
    simp only [Fintype.card_fin] at h
    convert h
  · rw [triangle_graph]
    exact (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simp)).2
      ⟨⟨⟨Fin.cast (Fintype.card_fin _), fun {a b} h => (SimpleGraph.top_adj _ _).2 fun e =>
        h.ne (Fin.cast_injective (Fintype.card_fin _) e)⟩, Fin.cast_injective (Fintype.card_fin _)⟩⟩

/-- For `k = 2` the triangle is accepted: it is 3-colorable. -/
example : threeColorabilityRegularHamiltonianDec 2 (bitEncode triangle) = true := by
  have hf : GraphColoringFeasible triangle := (Graph triangle).colorable_of_fintype
  simp [threeColorabilityRegularHamiltonianDec, bitDecode_bitEncode, triangle_wellFormed, hf]

/-- For `k = 3` the triangle is malformed: a vertex of a graph on three vertices has at most
two neighbors. -/
example : ¬ WellFormed 3 triangle := by
  classical
  rintro ⟨-, -, h, -⟩
  have h1 : (Graph triangle).degree 0 < 3 := by
    simpa using (Graph triangle).degree_lt_card_verts 0
  have : (3 : ℕ) < 3 := by
    convert h1 using 1
    convert (h.degree_eq 0).symm
  exact lt_irrefl _ this

/-- `K_4` is 3-regular and Hamiltonian, but it has a 4-clique, so it is not 3-colorable: for
`k = 3` it is a well-formed no-instance. -/
example : WellFormed 3 k4 ∧ threeColorabilityRegularHamiltonianDec 3 (bitEncode k4) = false := by
  have hw : WellFormed 3 k4 := by
    refine ⟨by unfold GraphColoring.WellFormed; decide, rfl, ?_, ?_⟩
    · rw [k4_graph]
      have h := SimpleGraph.IsRegularOfDegree.top (V := Fin 4)
      simp only [Fintype.card_fin] at h
      convert h
    · rw [k4_graph]
      exact (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simp)).2
        ⟨⟨⟨Fin.cast (Fintype.card_fin _), fun {a b} h => (SimpleGraph.top_adj _ _).2 fun e =>
          h.ne (Fin.cast_injective (Fintype.card_fin _) e)⟩,
          Fin.cast_injective (Fintype.card_fin _)⟩⟩
  have hf : ¬ GraphColoringFeasible k4 := by
    intro hc
    have h := SimpleGraph.Colorable.cliqueFree (m := 4) hc (by decide)
    rw [k4_graph] at h
    exact h Finset.univ ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩
  exact ⟨hw, by simp [threeColorabilityRegularHamiltonianDec, bitDecode_bitEncode, hf]⟩

/-- The number of colors must be `3`. -/
example : ¬ WellFormed 2 ((3, [(0, 1), (1, 2), (0, 2)], 4) : GraphColoringInstance) := fun h =>
  absurd h.2.1 (by decide)

open Classical in
/-- Two isolated vertices are 0-regular and 3-colorable with a simple edge list, but no
Hamiltonian cycle can visit both: the Hamiltonicity clause alone rejects them. -/
example : GraphColoring.WellFormed ((2, [], 3) : GraphColoringInstance) ∧
    (Graph ((2, [], 3) : GraphColoringInstance)).IsRegularOfDegree 0 ∧
    GraphColoringFeasible ((2, [], 3) : GraphColoringInstance) ∧
    ¬ WellFormed 0 ((2, [], 3) : GraphColoringInstance) := by
  have hbot : ∀ u v : Fin 2, ¬ (Graph ((2, [], 3) : GraphColoringInstance)).Adj u v := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨by unfold GraphColoring.WellFormed; decide, fun v => ?_,
    (Graph ((2, [], 3) : GraphColoringInstance)).colorable_of_fintype.mono (by simp), ?_⟩
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro w hw
    exact hbot v w ((SimpleGraph.mem_neighborFinset _ _ _).1 hw)
  · rintro ⟨-, -, -, h⟩
    obtain ⟨a, p, hp⟩ := h (by simp)
    cases p with
    | nil => exact SimpleGraph.Walk.not_isCycle_nil hp.isCycle
    | cons h _ => exact hbot _ _ h

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : threeColorabilityRegularHamiltonianDec 4 [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [threeColorabilityRegularHamiltonianDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonian
