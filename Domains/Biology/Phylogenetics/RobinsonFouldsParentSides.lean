/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsParentCode

/-!
# The exact split sides of a parent-tree code

The generated edge list describes the undirected parent edges. Restricting
the descendant sets of the nonroot vertices to the designated taxa gives one
side of every edge. Reversing the edge gives its complement.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

/-- **The child-side catalogue.** Restrict each nonroot descendant set to the designated taxa.

Source: derived here. -/
noncomputable def childSides {V X : Type*} [Fintype V] [Fintype X] [DecidableEq X]
    (root : V) (parent : V → V) (label : X → V) : Finset (Finset X) := by
  classical
  exact (Finset.univ.filter fun child => child ≠ root).image fun child =>
    Finset.univ.filter fun x => label x ∈ parentDescendants parent child

/-- **The split sides of a parent-tree code.** Each side is a child side or its complement.
This statement uses the original distance comparison in `splitSides`.

Source: derived here. -/
theorem splitSides_parentTreeCode {X : Type} [Fintype X] [DecidableEq X]
    {labels : List ℕ} {root : Fin labels.length} {parent : Fin labels.length → Fin labels.length}
    (hr : parent root = root) (lower : ∀ v, v ≠ root → (parent v).val < v.val)
    (label : X → Fin labels.length) :
    splitSides (graph (parentTreeCode labels root parent)) label =
      childSides root parent label ∪ (childSides root parent label).image (·ᶜ) := by
  classical
  let G : SimpleGraph (Fin labels.length) := graph (parentTreeCode labels root parent)
  have hG : G.IsTree := (parentTreeCode_wellFormed lower).2.2
  let R (v : Fin labels.length) : Finset X :=
    Finset.univ.filter fun p => label p ∈ parentDescendants parent v
  let side (u v : Fin labels.length) : Finset X :=
    Finset.univ.filter fun p => G.dist (label p) v < G.dist (label p) u
  have hd (v : Fin labels.length) (hv : v ≠ root) : side (parent v) v = R v := by
    have hs := (parentTreeCode_edgeSide hr lower hv).mem_iff_dist_lt hG.connected
    ext p
    simp only [side, R, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hs (label p)).symm
  have hup (v : Fin labels.length) (hv : v ≠ root) : side v (parent v) = (R v)ᶜ := by
    have ha : G.Adj (parent v) v :=
      (parentTreeCode_adj_iff lower _ _).mpr (Or.inr ⟨hv, rfl⟩)
    ext p
    have hne := hG.dist_ne_of_adj (label p) ha
    simp only [Finset.mem_compl, ← hd v hv, side, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hm (s : Finset X) : s ∈ splitSides G label ↔
      ∃ u v : Fin labels.length, G.Adj u v ∧ side u v = s := by
    simp only [splitSides, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, Prod.exists, side]
  have hc (s : Finset X) : s ∈ childSides root parent label ↔
      ∃ v : Fin labels.length, v ≠ root ∧ R v = s := by
    simp only [childSides, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, R]
  change splitSides G label = _
  ext s
  rw [hm, Finset.mem_union, hc, Finset.mem_image]
  constructor
  · rintro ⟨u, v, ha, hs⟩
    change (graph (parentTreeCode labels root parent)).Adj u v at ha
    rcases (parentTreeCode_adj_iff lower _ _).mp ha with ⟨hu, he⟩ | ⟨hv, he⟩
    · apply Or.inr
      refine ⟨R u, (hc _).mpr ⟨u, hu, rfl⟩, ?_⟩
      rw [← hup u hu, he]
      exact hs
    · apply Or.inl
      refine ⟨v, hv, ?_⟩
      rw [← hd v hv, he]
      exact hs
  · rintro (⟨v, hv, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨parent v, v, (parentTreeCode_adj_iff lower _ _).mpr (Or.inr ⟨hv, rfl⟩), hd v hv⟩
    · obtain ⟨v, hv, rfl⟩ := (hc t).mp ht
      exact ⟨v, parent v, (parentTreeCode_adj_iff lower _ _).mpr (Or.inl ⟨hv, rfl⟩), hup v hv⟩

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
