/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EdgeEmbeddingOnAGridDefs

namespace MetaMathlibExt.Complexity.NPComplete.EdgeEmbeddingOnAGrid

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : EdgeEmbeddingOnAGridInstance) :
    edgeEmbeddingOnAGridDec (bitEncode i) = true ↔
      WellFormed i ∧ EdgeEmbeddingOnAGridFeasible i := by
  simp [edgeEmbeddingOnAGridDec, bitDecode_bitEncode]

/-- Adjacency in an edge-list graph: distinct vertices with the edge listed in either
orientation. -/
private theorem adj_iff {n : ℕ} (es : List (ℕ × ℕ)) (u v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) := by
  simp [Cslib.Complexity.Karp.edgeGraph]

/-- A walk between distinct vertices starts with an edge at its first vertex. -/
private theorem first_adj {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (h : u ≠ v) : ∃ w, G.Adj u w ∧ s(u, w) ∈ p.edges := by
  cases p with
  | nil => exact absurd rfl h
  | cons ha p => exact ⟨_, ha, by simp⟩

/-- The edge `0 - 1` and the `M × N` grid. -/
private abbrev edge (M N : ℕ) : EdgeEmbeddingOnAGridInstance := (2, [(0, 1)], M, N)

/-- Both ends of the edge in row `0` of the `1 × 2` grid. -/
private theorem edge_feasible : EdgeEmbeddingOnAGridFeasible (edge 1 2) :=
  ⟨⟨⟨fun v => ((0 : Fin 1), Fin.cast rfl v), fun {a b} h =>
    ⟨fun e => h.ne (by simpa using congrArg Prod.snd e), Or.inl rfl⟩⟩,
    fun a b h => by simpa using congrArg Prod.snd h⟩⟩

/-- Two vertices do not fit one-to-one in the single cell of the `1 × 1` grid. -/
private theorem edge_infeasible : ¬ EdgeEmbeddingOnAGridFeasible (edge 1 1) := by
  rintro ⟨c⟩
  have := Fintype.card_le_of_injective c c.injective
  simp at this

/-- The decision problem accepts the encoding of `edge 1 2`. -/
example : edgeEmbeddingOnAGridDec (bitEncode (edge 1 2)) = true := by
  have hw : WellFormed (edge 1 2) := by unfold WellFormed; decide
  simp [edgeEmbeddingOnAGridDec, bitDecode_bitEncode, hw, edge_feasible]

/-- It rejects the encoding of the well-formed instance `edge 1 1`. -/
example : WellFormed (edge 1 1) ∧ edgeEmbeddingOnAGridDec (bitEncode (edge 1 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [edgeEmbeddingOnAGridDec, bitDecode_bitEncode, edge_infeasible]

/-- Cells share a row or a column to be adjacent: `(0, 0)` and `(1, 1)` are not. -/
example : (SimpleGraph.rookGraph 2 2).Adj (0, 0) (0, 1) ∧
    ¬ (SimpleGraph.rookGraph 2 2).Adj (0, 0) (1, 1) := by
  simp [SimpleGraph.rookGraph_adj]

/-- Malformed: a loop at `0`. The graph drops it, so the single vertex fits the `1 × 1` grid and
the feasibility predicate alone accepts the instance. -/
example : EdgeEmbeddingOnAGridFeasible (1, [(0, 0)], 1, 1) ∧
    ¬ WellFormed ((1, [(0, 0)], 1, 1) : EdgeEmbeddingOnAGridInstance) := by
  refine ⟨⟨⟨⟨fun _ => (0, 0), fun {a b} h => ?_⟩, fun a b _ => Subsingleton.elim a b⟩⟩,
    by unfold WellFormed; decide⟩
  exact absurd ((adj_iff _ _ _).1 h).1 (by
    have := Subsingleton.elim a b
    simpa using this)

/-- Malformed: an empty grid with no vertices. The empty graph fits, so the feasibility
predicate alone accepts the instance. -/
example : EdgeEmbeddingOnAGridFeasible (0, [], 0, 1) ∧
    ¬ WellFormed ((0, [], 0, 1) : EdgeEmbeddingOnAGridInstance) :=
  ⟨⟨⟨⟨fun v => v.elim0, fun {a} => a.elim0⟩, fun a => a.elim0⟩⟩, by unfold WellFormed; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : edgeEmbeddingOnAGridDec [true] = false := by
  have h : bitDecode (α := EdgeEmbeddingOnAGridInstance) [true] = none := rfl
  simp [edgeEmbeddingOnAGridDec, h]

end MetaMathlibExt.Complexity.NPComplete.EdgeEmbeddingOnAGrid
