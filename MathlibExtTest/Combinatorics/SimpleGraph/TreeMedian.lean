/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.TreeMedian

/-! Tests distinguish the two tied medians of a path, a singleton, and a graph with a cycle. -/

namespace SimpleGraph.TreeMedianTests

private abbrev P4 := pathGraph 4
private abbrev del (v : Fin 4) := P4.induce {v}ᶜ
private def side (v x : Fin 4) : Bool := decide (x < v)

private theorem path_del_reachable (v : Fin 4) (a b : ({v}ᶜ : Set (Fin 4))) :
    (del v).Reachable a b ↔ side v a = side v b := by
  have edge : ∀ (j x y : Fin 4), x ≠ j → y ≠ j → P4.Adj x y → side j x = side j y := by decide
  constructor
  · rintro ⟨w⟩; induction w with
    | nil => rfl
    | @cons x y _ h _ ih => exact (edge v x y x.property y.property h).trans ih
  · intro eq
    have routes : ∀ (j x y : Fin 4), x ≠ j → y ≠ j → side j x = side j y →
        x = y ∨ P4.Adj x y ∨ ∃ z, z ≠ j ∧ P4.Adj x z ∧ P4.Adj z y := by decide
    rcases routes v a b a.property b.property eq with h | h | ⟨z, hz, h1, h2⟩
    · exact (Subtype.ext h) ▸ Reachable.refl _
    · exact (show (del v).Adj a b from h).reachable
    · let z' : ({v}ᶜ : Set (Fin 4)) := ⟨z, hz⟩
      exact (show (del v).Adj a z' from h1).reachable.trans
        (show (del v).Adj z' b from h2).reachable

private def branchSize (v b : Fin 4) :=
  (Finset.univ.filter fun x => x ≠ v ∧ side v x = side v b).card

private theorem path_branch (v b : Fin 4) (hb : b ≠ v) :
    (P4.medianBranch v ((del v).connectedComponentMk ⟨b, hb⟩)).card = branchSize v b := by
  classical
  unfold branchSize medianBranch
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hx, eq⟩
    exact ⟨hx, (path_del_reachable v ⟨x, hx⟩ ⟨b, hb⟩).mp (ConnectedComponent.exact eq)⟩
  · rintro ⟨hx, eq⟩; exact ⟨hx, ConnectedComponent.sound ((path_del_reachable v _ _).mpr eq)⟩

private theorem path_step {v b : Fin 4} (h : P4.Adj v b) :
    P4.vertexDistanceSum b + 2 * branchSize v b = P4.vertexDistanceSum v + 4 := by
  have ht : P4.IsTree := isTree_pathGraph_add_one 3
  have step := ht.vertexDistanceSum_reroot h
  dsimp only at step
  rwa [path_branch] at step

-- Exactly the two inner vertices minimize; checking only neighbors is enough.
example (v : Fin 4) : (∀ y, P4.vertexDistanceSum v ≤ P4.vertexDistanceSum y) ↔ v = 1 ∨ v = 2 := by
  have ht : P4.IsTree := isTree_pathGraph_add_one 3
  rw [ht.isMedian_iff_neighbors]
  have localIff : (∀ b, P4.Adj v b → P4.vertexDistanceSum v ≤ P4.vertexDistanceSum b) ↔
      ∀ b, P4.Adj v b → 2 * branchSize v b ≤ 4 := by
    constructor <;> intro all b h <;> have s := path_step h <;> have l := all b h <;> omega
  rw [localIff]; exact (by decide : ∀ i : Fin 4, (∀ b, P4.Adj i b → 2 * branchSize i b ≤ 4) ↔
    i = 1 ∨ i = 2) v

-- Rerooting at the heavy branch strictly improves the endpoint by two units.
example : P4.vertexDistanceSum 0 = P4.vertexDistanceSum 1 + 2 := by
  have h := path_step (show P4.Adj 0 1 by decide)
  rw [show branchSize 0 1 = 3 by decide] at h; omega

example : (pathGraph 1).vertexDistanceSum 0 = 0 := by
  unfold vertexDistanceSum
  exact Finset.sum_eq_zero fun x _ => (Subsingleton.elim x (0 : Fin 1)) ▸ dist_self

-- In K₃ every vertex has distance sum two, but deleting one vertex leaves a single
-- two-vertex component. Thus the half-branch test genuinely needs the tree hypothesis.
private abbrev tri : SimpleGraph (Fin 3) := ⊤
private theorem tri_sum (v : Fin 3) : tri.vertexDistanceSum v = 2 := by
  have d (x : Fin 3) : tri.dist v x = if v = x then 0 else 1 := by
    split_ifs with eq
    · subst x; exact dist_self
    · exact dist_eq_one_iff_adj.mpr eq
  unfold vertexDistanceSum; simp only [d]
  exact (by decide : ∀ i : Fin 3, (∑ x : Fin 3, if i = x then 0 else 1 : ℕ) = 2) v

example : (∀ y, tri.vertexDistanceSum 0 ≤ tri.vertexDistanceSum y) ∧
    ¬ (∀ C : (tri.induce {0}ᶜ).ConnectedComponent, 2 * C.supp.ncard ≤ Fintype.card (Fin 3)) := by
  constructor
  · simp [tri_sum]
  · let H := tri.induce ({0}ᶜ : Set (Fin 3))
    let b : ({0}ᶜ : Set (Fin 3)) := ⟨1, by decide⟩
    let C := H.connectedComponentMk b
    have eq : tri.medianBranch 0 C = {1, 2} := by
      classical
      ext x
      simp only [medianBranch, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, _⟩; exact (by decide : ∀ z : Fin 3, z ≠ 0 → z ∈ ({1, 2} : Finset _)) x hx
      · intro mem
        have hx : x ≠ 0 := (by decide : ∀ z ∈ ({1, 2} : Finset (Fin 3)), z ≠ 0) x mem
        refine ⟨hx, ConnectedComponent.sound ?_⟩
        by_cases e : x = 1
        · subst x; exact Reachable.refl _
        · exact (show H.Adj ⟨x, hx⟩ b from e).reachable
    intro h; have bound := h C
    rw [← card_medianBranch tri 0 C, eq] at bound
    exact (by decide : ¬ (2 * ({1, 2} : Finset (Fin 3)).card ≤ Fintype.card (Fin 3))) bound

end SimpleGraph.TreeMedianTests
