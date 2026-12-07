/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.VertexRankingDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.VertexRanking

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open GraphColoring (GraphColoringInstance Graph)

/-- The path `0 - 1 - 2` with `K` colors. -/
private abbrev path (K : ℕ) : GraphColoringInstance := (3, [(0, 1), (1, 2)], K)

private theorem path_adj (K : ℕ) (u v : Fin 3) :
    (Graph (path K)).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2)] ∨ ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2)]) :=
  SimpleGraph.fromRel_adj _ _ _

/-- A walk on the path from an end vertex `u` to any other vertex passes through `1`, the only
neighbor of `u`. -/
private theorem one_mem_support (K : ℕ) {u v : Fin 3} (hu : u = 0 ∨ u = 2) (huv : u ≠ v)
    (p : (Graph (path K)).Walk u v) : (1 : Fin 3) ∈ p.support := by
  obtain ⟨d, hd, h0, h1⟩ := p.exists_boundary_dart {u} rfl (by simpa [eq_comm] using huv)
  have hsnd := p.dart_snd_mem_support_of_mem_darts hd
  rw [Set.mem_singleton_iff] at h0
  rw [Set.mem_singleton_iff] at h1
  have hadj := d.adj
  rw [h0] at hadj
  revert hsnd h1 hadj
  generalize d.snd = w
  intro hsnd h1 hadj
  rw [path_adj] at hadj
  rcases hu with rfl | rfl <;> fin_cases w <;> simp_all

/-- Ranks `0, 1, 0` along the path: the two vertices of rank `0` are separated by the vertex of
rank `1`. -/
private theorem path_ranking :
    IsVertexRanking (Graph (path 2)) (![0, 1, 0] : Fin 3 → Fin 2) := by
  intro u v p _ huv hc
  have key : ∀ a b : Fin 3, a ≠ b → (![0, 1, 0] : Fin 3 → Fin 2) a = ![0, 1, 0] b →
      a = 0 ∨ a = 2 := by decide
  have hu := key u v huv hc
  refine ⟨1, one_mem_support 2 hu huv p, ?_⟩
  rcases hu with rfl | rfl <;> decide

/-- The decision problem accepts the path with two colors. -/
example : vertexRankingDec (bitEncode (path 2)) = true := by
  have hw : WellFormed (path 2) := by unfold WellFormed GraphColoring.WellFormed; decide
  have hf : VertexRankingFeasible (path 2) := ⟨_, path_ranking⟩
  simp [vertexRankingDec, bitDecode_bitEncode, hw, hf]

/-- The walk `0, 1, 2` of the path. -/
private def walk012 : (Graph (path 2)).Walk 0 2 :=
  .cons ((path_adj 2 0 1).2 (by decide)) (.cons ((path_adj 2 1 2).2 (by decide)) .nil)

/-- Ranks `1, 0, 1` are not a ranking: on the path `0, 1, 2` no vertex outranks the ends. -/
example : ¬ IsVertexRanking (Graph (path 2)) (![1, 0, 1] : Fin 3 → Fin 2) := by
  intro h
  obtain ⟨w, hw, hlt⟩ := h walk012
    (by rw [SimpleGraph.Walk.isPath_def]; simp [walk012]) (by decide) (by decide)
  simp only [walk012, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> revert hlt <;> decide

/-- With one color both ends of an edge get the same rank and nothing outranks them, so a
single edge is a well-formed no-instance for `K = 1`. -/
example : WellFormed ((2, [(0, 1)], 1) : GraphColoringInstance) ∧
    vertexRankingDec (bitEncode ((2, [(0, 1)], 1) : GraphColoringInstance)) = false := by
  have hw : WellFormed ((2, [(0, 1)], 1) : GraphColoringInstance) := by
    unfold WellFormed GraphColoring.WellFormed; decide
  have hf : ¬ VertexRankingFeasible ((2, [(0, 1)], 1) : GraphColoringInstance) := by
    rintro ⟨c, hc⟩
    have hadj : (Graph ((2, [(0, 1)], 1) : GraphColoringInstance)).Adj 0 1 := by
      simp [Graph, Cslib.Complexity.Karp.edgeGraph]
    obtain ⟨w, -, hlt⟩ := hc (SimpleGraph.Walk.cons hadj .nil) (by simp) (by decide)
      (Subsingleton.elim _ _)
    exact absurd hlt (by simp [Fin.lt_def, Fin.val_eq_zero])
  exact ⟨hw, by simp [vertexRankingDec, bitDecode_bitEncode, hf]⟩

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphColoringInstance) :
    vertexRankingDec (bitEncode i) = true ↔ WellFormed i ∧ VertexRankingFeasible i := by
  simp [vertexRankingDec, bitDecode_bitEncode]

/-- A lone continuation bit is a truncated instance encoding. -/
example : vertexRankingDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [vertexRankingDec, h]

/-- A ranking bound larger than the vertex count is outside the instance domain. -/
example : ¬ WellFormed ((2, [(0, 1)], 3) : GraphColoringInstance) := fun h =>
  absurd h.2.2 (by decide)

/-- At least one color is needed. -/
example : ¬ WellFormed ((2, [(0, 1)], 0) : GraphColoringInstance) := fun h =>
  absurd h.2.1 (by decide)

end MetaMathlibExt.Complexity.NPComplete.VertexRanking
