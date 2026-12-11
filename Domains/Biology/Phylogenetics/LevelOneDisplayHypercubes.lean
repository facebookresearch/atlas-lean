/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.TreeOfBlobs
public import Mathlib.Data.Set.Card

/-!
# Reticulation switchings and displayed cluster systems

A switching chooses an actual incoming arc at each reticulation of a finite rooted binary
network. The resulting arborescence records the displayed tree by its family of nonempty
leaf clusters: deleting an unlabelled dead end removes an empty cluster, and suppressing a
unary vertex removes a duplicate. The underlying network type also permits parallel arcs;
the switching construction and cardinality bound do not require distinct parents.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.TreeOfBlobs.RootedBinaryNetwork

variable {X V E : Type*} [Finite V] [Finite E] (N : RootedBinaryNetwork X V E)

/-- For a finite rooted binary network `N`, its reticulations are the vertices of indegree two,
counting incoming arcs with multiplicity.

Sources: J. Döcker, S. Linz and C. Semple, *Hypercubes and Hamilton cycles of display sets of
rooted phylogenetic networks*, arXiv:2211.06549, §2 (without parallel arcs there). -/
abbrev Reticulation := {v : V // Nat.card {e : E // N.tgt e = v} = 2}

/-- In a finite rooted binary network `N`, a switching chooses one of the two actual incoming
arcs at each reticulation, independently. No choice is needed at any other vertex.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §3, ordered binary assignments. -/
abbrev Switching := (r : N.Reticulation) → {e : E // N.tgt e = r.1}

/-- For a switching `s` of a finite rooted binary network `N`, the switched digraph retains all
arcs except the unchosen incoming arc at each reticulation. Its vertex set is unchanged.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §3, the directed spanning tree `S`. -/
def switchedDigraph (s : N.Switching) : Digraph V where
  Adj u v := ∃ e, N.src e = u ∧ N.tgt e = v ∧
    ∀ h : Nat.card {f // N.tgt f = v} = 2, e = (s ⟨v, h⟩).1

private theorem switched_le (s : N.Switching) {u v : V} (h : (N.switchedDigraph s).Adj u v) :
    N.toDigraph.Adj u v := by
  obtain ⟨e, he, he', _⟩ := h
  exact ⟨e, he, he'⟩

private theorem unique_parent (s : N.Switching) {v : V} (hv : v ≠ N.root) :
    ∃! u, (N.switchedDigraph s).Adj u v := by
  by_cases hr : Nat.card {f // N.tgt f = v} = 2
  · let e := s ⟨v, hr⟩
    refine ⟨N.src e.1, ⟨e.1, rfl, e.2, fun _ => rfl⟩, ?_⟩
    rintro u ⟨f, hfu, _, hf⟩
    exact hfu.symm.trans (congrArg N.src (hf hr))
  · have h1 : Nat.card {f // N.tgt f = v} = 1 := by
      rcases N.degree_cases v hv with h | h | h <;> omega
    obtain ⟨hs, ⟨e⟩⟩ := Nat.card_eq_one_iff_unique.mp h1
    refine ⟨N.src e.1, ⟨e.1, rfl, e.2, fun h => (hr h).elim⟩, ?_⟩
    rintro u ⟨f, hfu, hf, _⟩
    exact hfu.symm.trans (congrArg (fun a : {g // N.tgt g = v} => N.src a.1)
      (hs.elim ⟨f, hf⟩ e))

/-- For every switching of a finite rooted binary network, the retained arcs form an arborescence
on all the original vertices with the original root. Unlabelled dead ends are not yet removed.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §3, the spanning tree of a bit string. -/
theorem switchedDigraph_isRootedTree (s : N.Switching) :
    (N.switchedDigraph s).IsRootedTree N.root := by
  refine Digraph.isRootedTree_iff.mpr ⟨?_, fun _ hv => N.unique_parent s hv, ?_⟩
  · exact fun u h => N.not_transGen_root u (.single (N.switched_le s h))
  · intro v
    induction v using N.wellFounded_adj.induction with
    | h v ih =>
      by_cases hv : v = N.root
      · exact hv ▸ .refl
      · obtain ⟨p, hp, _⟩ := N.unique_parent s hv
        exact (ih p (N.switched_le s hp)).tail hp

/-- For a switching `s` of a finite rooted binary network `N`, the cluster at `v` is the set of
labels reachable from `v` along retained parent-to-child arcs, including a path of length zero.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §§2–3 (clusters and switchings). -/
def switchedCluster (s : N.Switching) (v : V) : Set X :=
  {x | Relation.ReflTransGen (N.switchedDigraph s).Adj v (N.leaf x)}

/-- For a switching `s` of a finite rooted binary network `N`, the displayed cluster family
contains exactly the distinct nonempty sets of labels below vertices of the switched tree.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §§2–3 (clusters and suppression). -/
def displayedClusters (s : N.Switching) : Set (Set X) :=
  {A | A.Nonempty ∧ ∃ v, N.switchedCluster s v = A}

/-- For any finite rooted binary network and switching, the cluster of its root contains all taxa.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §§2–3; derived here from root reachability. -/
theorem switchedCluster_root (s : N.Switching) : N.switchedCluster s N.root = Set.univ :=
  Set.eq_univ_of_forall fun x => (N.switchedDigraph_isRootedTree s).2.2.2 (N.leaf x)

/-- A finite rooted binary network with `k` reticulations has exactly `2 ^ k` switchings. These
are choices of arcs, not tree topologies; different choices are counted even if they agree
after suppression.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §3 (ordered binary assignments). -/
theorem card_switching : Nat.card N.Switching = 2 ^ Nat.card N.Reticulation := by
  classical
  letI := Fintype.ofFinite N.Reticulation
  rw [Nat.card_pi]
  simp only [Subtype.property, Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

/-- In a finite rooted binary network with `k` reticulations the number of distinct displayed
cluster families is at most `2 ^ k`, even if different switchings display the same tree.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, §2, display set size. -/
theorem ncard_displayedClusters_le : (Set.range N.displayedClusters).ncard ≤
    2 ^ Nat.card N.Reticulation := by
  rw [← N.card_switching, ← Set.ncard_univ (α := N.Switching), ← Set.image_univ]
  exact Set.ncard_image_le

/-- For a finite rooted binary network with `k` reticulations, the number of distinct displayed
cluster families is `2 ^ k` if and only if two switchings displaying the same family are equal.

Sources: Döcker, Linz and Semple, arXiv:2211.06549, Theorem 4.1, cardinality argument. -/
theorem maximum_displayedClusters_iff : (Set.range N.displayedClusters).ncard =
    2 ^ Nat.card N.Reticulation ↔ Function.Injective N.displayedClusters := by
  rw [← N.card_switching, ← Set.ncard_univ (α := N.Switching), ← Set.image_univ,
    Set.ncard_image_iff, Set.injOn_univ]

end Domains.Biology.Phylogenetics.TreeOfBlobs.RootedBinaryNetwork
