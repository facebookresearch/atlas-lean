/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsParentCode

/-!
# Leaves in a tree code with decreasing parents

At a nonroot vertex, its parent is its only neighbour precisely when it has
no children. This identifies the leaf subtype used by the existing decision
language with the leaves of a typed gadget construction.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

/-- **Leaf test for a nonroot vertex.** The written edge list gives degree one exactly when
no nonroot vertex has that vertex as its parent.

Source: derived here. -/
theorem parentCode_leaf_iff {labels : List ℕ} {root v : Fin labels.length}
    {parent : Fin labels.length → Fin labels.length}
    (lower : ∀ w, w ≠ root → (parent w).val < w.val) (hv : v ≠ root) :
    (graph (parentTreeCode labels root parent)).degree v = 1 ↔
      ¬ ∃ w, w ≠ root ∧ parent w = v := by
  let G := graph (parentTreeCode labels root parent)
  have happ : G.Adj v (parent v) := (parentTreeCode_adj_iff lower _ _).mpr (Or.inl ⟨hv, rfl⟩)
  change G.degree v = 1 ↔ _
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  constructor
  · rintro ⟨u, _, hu⟩ ⟨w, hw, hwp⟩
    have hwa : G.Adj v w := (parentTreeCode_adj_iff lower _ _).mpr (Or.inr ⟨hw, hwp⟩)
    have hEq : w = parent v := (hu _ hwa).trans (hu _ happ).symm
    have h := lower w hw
    rw [hwp, hEq] at h
    exact (lt_asymm h (lower v hv)).elim
  · intro hc
    refine ⟨parent v, happ, fun w hw => ?_⟩
    exact ((parentTreeCode_adj_iff lower _ _).mp hw).elim (fun h => h.2.symm)
      (fun h => (hc ⟨w, h⟩).elim)

/-- **A root with two children is not a leaf.** Two distinct child vertices give two neighbours.

Source: derived here. -/
theorem parentCode_root_not_leaf {labels : List ℕ} {root : Fin labels.length}
    {parent : Fin labels.length → Fin labels.length}
    (lower : ∀ w, w ≠ root → (parent w).val < w.val) {u v : Fin labels.length}
    (hu : u ≠ root) (hv : v ≠ root) (hp : parent u = root) (hq : parent v = root) (hne : u ≠ v) :
    (graph (parentTreeCode labels root parent)).degree root ≠ 1 := by
  let G := graph (parentTreeCode labels root parent)
  have hu' : G.Adj root u := (parentTreeCode_adj_iff lower _ _).mpr (Or.inr ⟨hu, hp⟩)
  have hv' : G.Adj root v := (parentTreeCode_adj_iff lower _ _).mpr (Or.inr ⟨hv, hq⟩)
  intro h
  obtain ⟨w, _, hw⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp h
  exact hne ((hw u hu').trans (hw v hv').symm)

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
