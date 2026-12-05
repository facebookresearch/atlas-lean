/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityPlanarHamiltonianDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityPlanarHamiltonian

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open GraphColoring (GraphColoringInstance Graph GraphColoringFeasible)

/-- The triangle on `0, 1, 2` with three colors. -/
private abbrev triangle : GraphColoringInstance := (3, [(0, 1), (1, 2), (0, 2)], 3)

/-- The path `0 - 1 - 2` with three colors. -/
private abbrev path : GraphColoringInstance := (3, [(0, 1), (1, 2)], 3)

private theorem triangle_graph : Graph triangle = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The triangle is drawn with its corners at `(0, 0)`, `(1, 0)` and `(0, 1)`; two different
sides meet only in their common corner. -/
private theorem top_isPlanar : (⊤ : SimpleGraph (Fin 3)).IsPlanar := by
  right
  refine ⟨![(0, 0), (1, 0), (0, 1)], ?_, ?_, ?_⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  · intro v w h
    fin_cases v <;> fin_cases w <;> simp_all
  · intro v w x y h₁ h₂ hne p hp
    obtain ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩ := hp
    fin_cases v <;> fin_cases w <;> fin_cases x <;> fin_cases y <;>
      simp at h₁ h₂ hx hy hx' hy' ⊢ <;>
      first
      | exact absurd rfl hne
      | exact absurd (Set.pair_comm _ _) hne
      | (have e : p = (0, 0) := Prod.ext (by linarith) (by linarith)
         simp [e])
      | (have e : p = (1, 0) := Prod.ext (by linarith) (by linarith)
         simp [e])
      | (have e : p = (0, 1) := Prod.ext (by linarith) (by linarith)
         simp [e])

/-- The cycle `0, 1, 2, 0` visits every vertex of the triangle once. -/
private theorem top_isHamiltonian : (⊤ : SimpleGraph (Fin 3)).IsHamiltonian :=
  (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simp)).2
    ⟨⟨⟨Fin.cast (Fintype.card_fin _), fun {a b} h => (SimpleGraph.top_adj _ _).2 fun e =>
      h.ne (Fin.cast_injective (Fintype.card_fin _) e)⟩, Fin.cast_injective (Fintype.card_fin _)⟩⟩

/-- The triangle is planar and Hamiltonian, and 3-colorable: the decision problem accepts it. -/
example : threeColorabilityPlanarHamiltonianDec (bitEncode triangle) = true := by
  have hw : WellFormed triangle :=
    ⟨by unfold GraphColoring.WellFormed; decide, rfl, triangle_graph ▸ top_isPlanar, le_rfl,
      triangle_graph ▸ top_isHamiltonian⟩
  have hf : GraphColoringFeasible triangle := (Graph triangle).colorable_of_fintype
  simp [threeColorabilityPlanarHamiltonianDec, bitDecode_bitEncode, hw, hf]

/-- The edge `{0, 1}` of the path is a bridge, so the path is not Hamiltonian. -/
private theorem path_not_isHamiltonian : ¬ (Graph path).IsHamiltonian := by
  have hadj : ∀ u v : Fin 3, (Graph path).Adj u v ↔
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

/-- The path is planar and 3-colorable but not Hamiltonian: the decision problem rejects it. -/
example : threeColorabilityPlanarHamiltonianDec (bitEncode path) = false := by
  have h : ¬ WellFormed path := fun h => path_not_isHamiltonian h.2.2.2.2
  simp [threeColorabilityPlanarHamiltonianDec, bitDecode_bitEncode, h]

/-- Mathlib counts the one-vertex graph as Hamiltonian; the bound `3 ≤ n` rejects it. -/
example : (Graph ((1, [], 3) : GraphColoringInstance)).IsHamiltonian ∧
    ¬ WellFormed ((1, [], 3) : GraphColoringInstance) :=
  ⟨fun h => (h (by simp)).elim, fun h => absurd h.2.2.2.1 (by decide)⟩

/-- The number of colors must be `3`. -/
example : ¬ WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 4) : GraphColoringInstance) := fun h =>
  absurd h.2.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : threeColorabilityPlanarHamiltonianDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [threeColorabilityPlanarHamiltonianDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityPlanarHamiltonian
