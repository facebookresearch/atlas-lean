/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount
public import Mathlib.Data.List.Destutter

/-! # Chains of leaves in an unrooted binary tree

The local adjacency test describes a walk, not necessarily a path. Consecutive repeats of a
parent are allowed: in particular, the two leaves at an end of a chain can be a cherry.
-/

@[expose] public section

namespace MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.UnrootedBinaryTree

/-- The parent of a taxon of a finite unrooted binary tree is its labelled leaf's unique neighbor.

Sources: Kelk, Meuwese and van Iersel, JGAA 30 (2026), §2, doi:10.7155/jgaa.v30i1.3194. -/
noncomputable def leafParent {X : Type} (T : UnrootedBinaryTree X) (x : X) : T.V :=
  (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (T.label x).property).choose

/-- In an unrooted binary tree, any neighbor of the leaf labelled `x` is its parent.

Sources: Kelk, Meuwese and van Iersel, JGAA 30 (2026), §2; derived from degree one. -/
theorem leafParent_eq_of_adj {X : Type} (T : UnrootedBinaryTree X) {x : X} {v : T.V}
    (h : T.G.Adj (T.label x) v) : T.leafParent x = v :=
  ((SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (T.label x).property).choose_spec.2 v h).symm

/-- A labelled-tree isomorphism takes a taxon's parent to the same taxon's parent, provided the
isomorphism takes every labelled leaf to the corresponding labelled leaf.

Sources: derived here from the leaf-preserving isomorphism and degree-one definitions in
Kelk, Meuwese and van Iersel, JGAA 30 (2026), §2. -/
theorem map_leafParent {X : Type} {T U : UnrootedBinaryTree X} (e : T.G ≃g U.G)
    (he : ∀ x, e (T.label x) = U.label x) (x : X) : e (T.leafParent x) = U.leafParent x := by
  apply Eq.symm
  apply U.leafParent_eq_of_adj
  rw [← he x]
  exact e.map_rel_iff.mpr
    (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (T.label x).property).choose_spec.1

/-- The consecutive-parent test: a nonempty list of distinct taxa in an unrooted binary tree is a
chain when consecutive parents are equal or adjacent. A nonconsecutive parent may repeat.

Sources: Kelk, Meuwese and van Iersel, JGAA 30 (2026), §2, doi:10.7155/jgaa.v30i1.3194. -/
def IsLeafChain {X : Type} (T : UnrootedBinaryTree X) (xs : List X) : Prop :=
  xs ≠ [] ∧ xs.Nodup ∧ (xs.map T.leafParent).IsChain (fun u v => u = v ∨ T.G.Adj u v)

/-- Removing consecutive repetitions from a list of vertices whose consecutive entries are equal
or adjacent leaves a list with adjacent consecutive entries, in any simple graph.

Sources: derived here, using Mathlib's `List.destutter` (collapse consecutive equal entries). -/
theorem isChain_destutter_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V} {vs : List V}
    (h : vs.IsChain (fun u v => u = v ∨ G.Adj u v)) : (vs.destutter (· ≠ ·)).IsChain G.Adj := by
  have step (l : List V) (a p : V) (hl : (a :: l).IsChain (fun u v => u = v ∨ G.Adj u v))
      (hp : G.Adj p a) : (p :: l.destutter' (· ≠ ·) a).IsChain G.Adj := by
    induction l generalizing a p with
    | nil => simpa using hp
    | cons b l ih =>
      obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp hl
      by_cases he : a = b
      · subst b
        simpa [List.destutter'_cons] using ih a p ht hp
      · rw [List.destutter'_cons_pos (R := (· ≠ ·)) l he]
        exact List.isChain_cons_cons.mpr ⟨hp, ih b a ht (hab.resolve_left he)⟩
  cases vs with
  | nil => simp
  | cons a l =>
    rw [List.destutter_cons']
    induction l generalizing a with
    | nil => simp
    | cons b l ih =>
      obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp h
      by_cases he : a = b
      · subst b
        simpa [List.destutter'_cons] using ih a ht
      · rw [List.destutter'_cons_pos (R := (· ≠ ·)) l he]
        exact step l b a ht (hab.resolve_left he)

/-- A simple-path leaf chain passes the consecutive-parent test, and its parent list after
collapsing consecutive equal entries has no duplicate. Thus endpoint cherries are allowed but
no parent can be revisited after leaving it.

Sources: strengthening of the chain predicate of Kelk, Meuwese and van Iersel, JGAA 30 (2026),
§2, derived here. -/
noncomputable def IsPathLeafChain {X : Type} (T : UnrootedBinaryTree X) (xs : List X) : Prop := by
  classical
  exact T.IsLeafChain xs ∧ ((xs.map T.leafParent).destutter (· ≠ ·)).Nodup

end MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.UnrootedBinaryTree
