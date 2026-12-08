/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Decidable adjacency, degrees and connectivity of complete bipartite graphs

For types `V` and `W`, Mathlib's `completeBipartiteGraph V W` is the simple graph on `V ⊕ W` whose
edges join each vertex `Sum.inl v` to each vertex `Sum.inr w`. This module makes its adjacency
relation decidable, which Mathlib does not, so that its neighbour sets are finite when `V` and `W`
are finite, and it computes its degrees and its connectivity.

## Main results

* `SimpleGraph.degree_completeBipartiteGraph_inl`, `SimpleGraph.degree_completeBipartiteGraph_inr`:
  for finite `V` and `W`, a vertex `Sum.inl v` has degree `Fintype.card W`, and a vertex
  `Sum.inr w` has degree `Fintype.card V`.
* `SimpleGraph.connected_completeBipartiteGraph`: for nonempty `V` and `W`, the graph is
  connected.

## Implementation notes

`SimpleGraph.CompleteBipartiteGraph.adjDecidable` is the `DecidableRel` instance for the adjacency
relation, read off its definition `v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft`.
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*}

/-- Adjacency in `completeBipartiteGraph V W` is decidable, as its definition
`v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft` is. -/
instance CompleteBipartiteGraph.adjDecidable : DecidableRel (completeBipartiteGraph V W).Adj :=
  fun v w => inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

/-- **Complete bipartite graphs with nonempty parts are connected.** For nonempty types `V` and
`W`, the complete bipartite graph `completeBipartiteGraph V W` on `V ⊕ W` is connected.

Source: derived here: two vertices of the same part are joined through a vertex of the other
part. -/
theorem connected_completeBipartiteGraph [Nonempty V] [Nonempty W] :
    (completeBipartiteGraph V W).Connected := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have h (x : V ⊕ W) : (completeBipartiteGraph V W).Reachable x (Sum.inl v₀) := by
    rcases x with v | w
    · have h₁ : (completeBipartiteGraph V W).Adj (Sum.inl v) (Sum.inr w₀) := by simp
      have h₂ : (completeBipartiteGraph V W).Adj (Sum.inr w₀) (Sum.inl v₀) := by simp
      exact h₁.reachable.trans h₂.reachable
    · have h₁ : (completeBipartiteGraph V W).Adj (Sum.inr w) (Sum.inl v₀) := by simp
      exact h₁.reachable
  exact ⟨fun x y => (h x).trans (h y).symm⟩

variable [Fintype V] [Fintype W]

/-- **Degrees of the first part of a complete bipartite graph.** For finite types `V` and `W`,
every vertex `Sum.inl v` of `completeBipartiteGraph V W` has degree `Fintype.card W`.

Source: derived here: the neighbours of `Sum.inl v` are the vertices `Sum.inr w`. -/
theorem degree_completeBipartiteGraph_inl (v : V) :
    (completeBipartiteGraph V W).degree (Sum.inl v) = Fintype.card W := by
  rw [← card_neighborFinset_eq_degree]
  have h : (completeBipartiteGraph V W).neighborFinset (Sum.inl v) =
      Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  rw [h, Finset.card_map, Finset.card_univ]

/-- **Degrees of the second part of a complete bipartite graph.** For finite types `V` and `W`,
every vertex `Sum.inr w` of `completeBipartiteGraph V W` has degree `Fintype.card V`.

Source: derived here: the neighbours of `Sum.inr w` are the vertices `Sum.inl v`. -/
theorem degree_completeBipartiteGraph_inr (w : W) :
    (completeBipartiteGraph V W).degree (Sum.inr w) = Fintype.card V := by
  rw [← card_neighborFinset_eq_degree]
  have h : (completeBipartiteGraph V W).neighborFinset (Sum.inr w) =
      Finset.univ.map Function.Embedding.inl := by
    ext x
    cases x <;> simp
  rw [h, Finset.card_map, Finset.card_univ]

end SimpleGraph
