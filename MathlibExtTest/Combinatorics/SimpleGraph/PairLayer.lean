/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.PairLayer

/-!
# Tests for pair-layer graphs

Layer counts at several depths and base sizes, exact adjacency and non-adjacency between and
within layers, the depth-zero graph, bipartiteness, and relabelling of base labels.
-/

open SimpleGraph Finset

namespace MathlibExtTest.Combinatorics.SimpleGraph.PairLayer

/-! ### Layer counts -/

/-- Four base labels give layers of sizes `4, 6, 15, 105`. -/
example : Fintype.card (PairLayer (Fin 4) 0) = 4 := by
  simp [PairLayer.card_zero]

example : Fintype.card (PairLayer (Fin 4) 1) = 6 := by
  rw [PairLayer.card_succ, PairLayer.card_zero, Fintype.card_fin]
  decide

example : Fintype.card (PairLayer (Fin 4) 2) = 15 := by
  rw [PairLayer.card_eq_iterate, Fintype.card_fin]
  decide

example : Fintype.card (PairLayer (Fin 4) 3) = 105 := by
  rw [PairLayer.card_eq_iterate, Fintype.card_fin]
  decide

/-- Three base labels are a fixed point of the recurrence: every layer has three vertices. -/
example (i : ℕ) : Fintype.card (PairLayer (Fin 3) i) = 3 := by
  induction i with
  | zero => simp [PairLayer.card_zero]
  | succ i ih => rw [PairLayer.card_succ, ih]; decide

/-- Two base labels give one vertex in layer `1` and none from layer `2` on. -/
example : Fintype.card (PairLayer (Fin 2) 1) = 1 ∧ IsEmpty (PairLayer (Fin 2) 2) := by
  refine ⟨?_, Fintype.card_eq_zero_iff.mp ?_⟩ <;>
    rw [PairLayer.card_eq_iterate, Fintype.card_fin] <;> decide

/-- The count by enumeration agrees with the recurrence on a small layer. -/
example : Fintype.card (PairLayer (Fin 3) 1) = 3 := by
  decide

/-- The vertices of all layers together: `3 + 3 = 6` for three base labels and depth `1`. -/
example : Fintype.card (PairLayerVertex (Fin 3) 1) = 6 := by
  decide

/-! ### Parents and adjacency -/

/-- A base label `a : Fin 4`, as a vertex of layer `0`. -/
abbrev b (a : Fin 4) : PairLayer (Fin 4) 0 := a

/-- The vertex `{0, 1}` of layer `1` over four base labels. -/
abbrev y₀₁ : PairLayer (Fin 4) 1 := ⟨{b 0, b 1}, by decide⟩

/-- The vertex `{0, 2}` of layer `1` over four base labels. -/
abbrev y₀₂ : PairLayer (Fin 4) 1 := ⟨{b 0, b 2}, by decide⟩

/-- The vertex `{2, 3}` of layer `1` over four base labels. -/
abbrev y₂₃ : PairLayer (Fin 4) 1 := ⟨{b 2, b 3}, by decide⟩

/-- The vertex `{{0, 1}, {0, 2}}` of layer `2` over four base labels. -/
abbrev z : PairLayer (Fin 4) 2 := ⟨{y₀₁, y₀₂}, by decide +kernel⟩

example (y : PairLayer (Fin 4) 1) : #y.parents = 2 := by
  simp

example : y₀₁.parents = {b 0, b 1} := rfl

/-- A base label is adjacent to the pairs containing it, in both orders. -/
example : (pairLayerGraph (Fin 4) 2).Adj ⟨0, b 0⟩ ⟨1, y₀₁⟩ :=
  (pairLayerGraph_adj_succ_iff (i := 0) (by decide) _ _).2 (by decide)

example : (pairLayerGraph (Fin 4) 2).Adj ⟨1, y₀₁⟩ ⟨0, b 1⟩ :=
  ((pairLayerGraph_adj_succ_iff (i := 0) (by decide) _ _).2 (by decide)).symm

/-- A base label is not adjacent to a pair avoiding it. -/
example : ¬(pairLayerGraph (Fin 4) 2).Adj ⟨0, b 2⟩ ⟨1, y₀₁⟩ := fun h ↦
  absurd ((pairLayerGraph_adj_succ_iff (i := 0) (by decide) _ _).1 h) (by decide)

/-- Between layers `1` and `2`, adjacency is again membership. -/
example : (pairLayerGraph (Fin 4) 2).Adj ⟨1, y₀₂⟩ ⟨2, z⟩ :=
  (pairLayerGraph_adj_succ_iff (i := 1) (by decide) _ _).2 (by decide +kernel)

example : ¬(pairLayerGraph (Fin 4) 2).Adj ⟨1, y₂₃⟩ ⟨2, z⟩ := fun h ↦
  absurd ((pairLayerGraph_adj_succ_iff (i := 1) (by decide) _ _).1 h) (by decide +kernel)

/-- Vertices of the same layer are never adjacent, even when they share a parent. -/
example : ¬(pairLayerGraph (Fin 4) 2).Adj ⟨1, y₀₁⟩ ⟨1, y₀₂⟩ :=
  pairLayerGraph_not_adj_of_level_eq rfl

/-- A base label is not adjacent to a vertex of layer `2`, even one built from it. -/
example : ¬(pairLayerGraph (Fin 4) 2).Adj ⟨0, b 0⟩ ⟨2, z⟩ := fun h ↦ by
  have := pairLayerGraph_adj_level h
  simp at this

/-- Every neighbour of a vertex of the top layer lies in the layer just below it. -/
example (u : PairLayerVertex (Fin 4) 2) (h : (pairLayerGraph (Fin 4) 2).Adj ⟨2, z⟩ u) :
    (u.1 : ℕ) = 1 := by
  have h' := pairLayerGraph_adj_level h
  have h₂ : ((⟨2, z⟩ : PairLayerVertex (Fin 4) 2).1 : ℕ) = 2 := rfl
  have hu := u.1.isLt
  omega

/-! ### Depth zero and bipartiteness -/

example : pairLayerGraph (Fin 5) 0 = ⊥ :=
  pairLayerGraph_zero _

example (u v : PairLayerVertex ℕ 0) : ¬(pairLayerGraph ℕ 0).Adj u v := by
  simp

example : Fintype.card (PairLayerVertex (Fin 5) 0) = 5 := by
  decide

example : (pairLayerGraph (Fin 4) 3).IsBipartite :=
  pairLayerGraph_isBipartite _ _

example : (pairLayerGraph ℕ 7).IsBipartiteWith {v | Even (v.1 : ℕ)} {v | Odd (v.1 : ℕ)} :=
  pairLayerGraph_isBipartiteWith _ _

/-! ### Relabelling -/

/-- The swap of the base labels `0` and `1`. -/
abbrev e : Fin 4 ≃ Fin 4 := Equiv.swap 0 1

/-- On layer `0` the isomorphism is the relabelling itself. -/
example : Iso.pairLayerGraph e 2 ⟨0, b 0⟩ = ⟨0, b 1⟩ := by
  rw [Iso.pairLayerGraph_apply_zero]
  rfl

/-- On layer `1` it relabels both parents: `{0, 2}` goes to `{1, 2}`. -/
example : (PairLayer.relabel e 1 y₀₂).parents = {b 1, b 2} := by
  decide +kernel

/-- On layer `2` it relabels the parents' parents: `{{0, 1}, {0, 2}}` goes to
`{{0, 1}, {1, 2}}`. -/
example : (PairLayer.relabel e 2 z).parents.image PairLayer.parents =
    {{b 0, b 1}, {b 1, b 2}} := by
  decide +kernel

/-- The isomorphism preserves adjacency. -/
example : (pairLayerGraph (Fin 4) 2).Adj (Iso.pairLayerGraph e 2 ⟨1, y₀₂⟩)
    (Iso.pairLayerGraph e 2 ⟨2, z⟩) := by
  rw [Iso.map_adj_iff]
  exact (pairLayerGraph_adj_succ_iff (i := 1) (by decide) _ _).2 (by decide +kernel)

/-- Base labels of different types with the same number of elements. -/
example : Nonempty (pairLayerGraph (Fin 3) 2 ≃g pairLayerGraph (Option (Fin 2)) 2) :=
  nonempty_iso_pairLayerGraph (by simp) 2

/-- A bijection between different types of base labels extends to the graphs. -/
example (a : Fin 2 ⊕ Fin 1) :
    Iso.pairLayerGraph (Equiv.sumComm (Fin 2) (Fin 1)) 3 ⟨0, a⟩ = ⟨0, a.swap⟩ :=
  Iso.pairLayerGraph_apply_zero _ _ _

/-- Any bijection of base labels extends, with no finiteness assumption. -/
example {β : Type} (f : ℕ ≃ β) (d : ℕ) (a : ℕ) :
    Iso.pairLayerGraph f d ⟨0, a⟩ = ⟨0, f a⟩ :=
  Iso.pairLayerGraph_apply_zero _ _ _

end MathlibExtTest.Combinatorics.SimpleGraph.PairLayer
