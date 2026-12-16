/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.VertexKCutDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.VertexKCut

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The path `0 - 1 - 2` with unit weights, the given pairs and the bound `K`. -/
private abbrev path (pairs : List (ℕ × ℕ)) (K : ℕ) : VertexKCutInstance :=
  (3, [(0, 1), (1, 2)], pairs, [1, 1, 1], K)

private theorem path_adj (pairs : List (ℕ × ℕ)) (K : ℕ) (u v : Fin 3) :
    (Graph (path pairs K)).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2)] ∨ ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2)]) :=
  SimpleGraph.fromRel_adj _ _ _

/-- Removing the middle vertex, of weight `1`, separates `0` from `2`. -/
private theorem middle_cut : VertexKCutFeasible (path [(0, 2)] 1) := by
  refine ⟨{1}, by decide, by decide, ?_⟩
  intro p hp hs ht hsC htC hr
  simp only [List.mem_singleton] at hp
  subst hp
  obtain ⟨w⟩ := hr
  obtain ⟨⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hd⟩, -, h0, h1⟩ :=
    w.exists_boundary_dart {x | (x : Fin 3) = 0} rfl (by simp)
  simp only [Set.mem_ofPred_eq] at h0 h1
  subst h0
  simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, path_adj] at hd
  simp only [Set.mem_compl_iff, Finset.coe_singleton, Set.mem_singleton_iff] at hb
  fin_cases b <;> simp_all

/-- The decision problem accepts the path with terminals `0, 2` and budget one. -/
example : vertexKCutDec (bitEncode (path [(0, 2)] 1)) = true := by
  have hw : WellFormed (path [(0, 2)] 1) := by unfold WellFormed; decide
  simp [vertexKCutDec, bitDecode_bitEncode, hw, middle_cut]

/-- The budget `0` is too small: the middle vertex has weight `1`, and no other vertex may be
removed, since `0` and `2` are terminals. The instance is still malformed, as `K` must be
positive; feasibility alone fails too. -/
example : ¬ VertexKCutFeasible (path [(0, 2)] 0) := by
  rintro ⟨C, hC, hw, hcut⟩
  have h0 : (0 : Fin 3) ∉ C := fun h => ((hC 0 h (0, 2) (by simp)).1 rfl)
  have h2 : (2 : Fin 3) ∉ C := fun h => ((hC 2 h (0, 2) (by simp)).2 rfl)
  by_cases h1 : (1 : Fin 3) ∈ C
  · have : (1 : ℕ) ≤ ∑ v ∈ C, [1, 1, 1].getD (v : ℕ) 0 :=
      Finset.single_le_sum (f := fun v : Fin 3 => [1, 1, 1].getD (v : ℕ) 0)
        (fun _ _ => Nat.zero_le _) h1
    exact absurd (this.trans hw) (by decide)
  · apply hcut (0, 2) (by simp) (by decide) (by decide) (by simpa using h0) (by simpa using h2)
    have e01 : ((Graph (path [(0, 2)] 0)).induce ((C : Set (Fin 3))ᶜ)).Adj
        ⟨0, by simpa using h0⟩ ⟨1, by simpa using h1⟩ := by
      simp [SimpleGraph.comap_adj, path_adj]
    have e12 : ((Graph (path [(0, 2)] 0)).induce ((C : Set (Fin 3))ᶜ)).Adj
        ⟨1, by simpa using h1⟩ ⟨2, by simpa using h2⟩ := by
      simp [SimpleGraph.comap_adj, path_adj]
    exact e01.reachable.trans e12.reachable

/-- Adjacent terminals are never separated: neither may be removed, and their edge survives. -/
example : ¬ VertexKCutFeasible (path [(0, 1)] 5) := by
  rintro ⟨C, hC, -, hcut⟩
  have h0 : (0 : Fin 3) ∈ ((C : Set (Fin 3))ᶜ) := fun h => (hC 0 h (0, 1) (by simp)).1 rfl
  have h1 : (1 : Fin 3) ∈ ((C : Set (Fin 3))ᶜ) := fun h => (hC 1 h (0, 1) (by simp)).2 rfl
  apply hcut (0, 1) (by simp) (by decide) (by decide) h0 h1
  have e : ((Graph (path [(0, 1)] 5)).induce ((C : Set (Fin 3))ᶜ)).Adj ⟨0, h0⟩ ⟨1, h1⟩ := by
    simp [SimpleGraph.comap_adj, path_adj]
  exact e.reachable

/-- A pair `(v, v)` is never separated. -/
example : ¬ VertexKCutFeasible (path [(0, 0)] 5) := by
  rintro ⟨C, hC, -, hcut⟩
  have h0 : (0 : Fin 3) ∈ ((C : Set (Fin 3))ᶜ) := fun h => (hC 0 h (0, 0) (by simp)).1 rfl
  exact hcut (0, 0) (by simp) (by decide) (by decide) h0 h0 (SimpleGraph.Reachable.refl _)

/-- There must be one weight per vertex. -/
example : ¬ WellFormed ((3, [(0, 1), (1, 2)], [(0, 2)], [1, 1], 1) : VertexKCutInstance) := by
  unfold WellFormed; decide

/-- Both vertices of each pair must be vertices. -/
example : ¬ WellFormed (path [(0, 3)] 1) := by unfold WellFormed; decide

/-- The bound must be positive. -/
example : ¬ WellFormed (path [(0, 2)] 0) := by unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : vertexKCutDec [true] = false := by
  have h : bitDecode (α := VertexKCutInstance) [true] = none := rfl
  simp [vertexKCutDec, h]

end MetaMathlibExt.Complexity.NPComplete.VertexKCut
