/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.ListChromaticIndex

/-!
# Tests for the list chromatic index of a loopless multigraph

On two vertices with two parallel edges, lists of two colors suffice, the choice number is at
most two, and the line graph is 2-colorable. With no edges, the choice number is zero.
-/

@[expose] public section

namespace MathlibExtTest.GraphTheory.ListChromaticIndex

/-- A multigraph on two vertices with two parallel edges between them. -/
private def parallelEdges : SimpleGraph.EdgeIndexedMultigraph (Fin 2) (Fin 2) where
  ends := fun _ => s(0, 1)
  loopless := by
    intro e v h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact absurd (h0.trans h1.symm) (by decide)
    · exact absurd (h0.trans h1.symm) (by decide)

/-- A multigraph on two vertices with no edges. -/
private def emptyEdges : SimpleGraph.EdgeIndexedMultigraph (Fin 2) Empty where
  ends := fun e => nomatch e
  loopless := fun e _ => nomatch e

/-- Lists of two colors suffice on two parallel edges. -/
example : parallelEdges.lineGraph.IsListColorable 2 := by
  have hcard : Nat.card (Fin 2) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  have h := (MathlibExt.GraphTheory.ListChromaticIndexWanted.exists_listChromaticIndex
    parallelEdges).1
  rwa [hcard] at h

/-- The choice number of two parallel edges is at most two. -/
example : ∃ k, parallelEdges.lineGraph.IsChoiceNumber k ∧ k ≤ 2 := by
  obtain ⟨h, k, hk, -⟩ :=
    MathlibExt.GraphTheory.ListChromaticIndexWanted.exists_listChromaticIndex parallelEdges
  have hcard : Nat.card (Fin 2) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hcard] at h
  refine ⟨k, hk, ?_⟩
  by_contra hcon
  have hlt : 2 < k := by omega
  exact hk.2 2 hlt h

/-- Two parallel edges are 2-colorable. -/
example : parallelEdges.lineGraph.Colorable 2 := by
  have hcard : Nat.card (Fin 2) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  have h := (MathlibExt.GraphTheory.ListChromaticIndexWanted.exists_listChromaticIndex
    parallelEdges).1
  rw [hcard] at h
  exact h.colorable

/-- With no edges the list chromatic index is zero. -/
example : ∃ k, emptyEdges.lineGraph.IsChoiceNumber k ∧ k = 0 := by
  obtain ⟨-, k, hk, h0⟩ :=
    MathlibExt.GraphTheory.ListChromaticIndexWanted.exists_listChromaticIndex emptyEdges
  exact ⟨k, hk, h0 inferInstance⟩

open MathlibExt.GraphTheory.ListChromaticIndexWanted (exists_listChromaticIndex)

-- The numerical index names the least bound, not just some workable list size.
private theorem index_spec {V E : Type*} [Finite E] (M : SimpleGraph.EdgeIndexedMultigraph V E) :
    M.lineGraph.IsChoiceNumber M.listChromaticIndex ∧ (IsEmpty E → M.listChromaticIndex = 0) :=
  (exists_listChromaticIndex M).2.choose_spec

example {V E : Type*} [Finite E] (M : SimpleGraph.EdgeIndexedMultigraph V E) :
    M.listChromaticIndex ≤ Nat.card E :=
  le_of_not_gt fun hlt => (index_spec M).1.2 _ hlt (exists_listChromaticIndex M).1

example : emptyEdges.listChromaticIndex = 0 := (index_spec emptyEdges).2 inferInstance

-- A common singleton list does not suffice for two parallel edges.
example : parallelEdges.listChromaticIndex = 2 := by
  have h := (index_spec parallelEdges).1
  have hi : parallelEdges.listChromaticIndex ≤ 2 := le_of_not_gt fun hlt =>
    h.2 _ hlt (by simpa [Nat.card_eq_fintype_card] using (exists_listChromaticIndex parallelEdges).1)
  apply Nat.le_antisymm hi
  by_contra! hlt
  have hone := h.1.mono (show parallelEdges.listChromaticIndex ≤ 1 by omega)
  obtain ⟨c⟩ := hone.colorable
  have hadj : parallelEdges.lineGraph.Adj 0 1 := parallelEdges.lineGraph_adj.mpr
    ⟨by decide, 0, by simp [SimpleGraph.EdgeIndexedMultigraph.Inc, parallelEdges],
      by simp [SimpleGraph.EdgeIndexedMultigraph.Inc, parallelEdges]⟩
  exact c.valid hadj (Subsingleton.elim _ _)

end MathlibExtTest.GraphTheory.ListChromaticIndex
