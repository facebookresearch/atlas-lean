/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Mathlib.Data.Finset.SymmDiff

/-!
# The Robinson–Foulds distance via the LCA mapping

A rooted phylogenetic tree with no unary node is encoded here by its clusters, a hierarchy `H`
on its leaf set `L` (`Cslib.Bioinformatics.Phylogenetics.Splits.IsHierarchy`): the nodes of the
tree correspond to the members of `H`, the root to `L`, the leaves to the singletons, and the
non-root internal nodes to the members with at least two elements other than `L`
(`internalClusters`). A fully binary tree is encoded by a binary hierarchy
(`MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.IsBinaryHierarchy`). For such trees `S` and
`T`, this module defines the unnormalized Robinson–Foulds distance `rfDist` and the cluster of a
least common ancestor `lcaCluster`, and proves the two lemmas of Bansal, Burleigh, Eulenstein and
Fernández-Baca that compute the distance of trees with the same leaf set from the LCA mapping.

## Main definitions

* `internalClusters L H`: the clusters of the non-root internal nodes.
* `rfDist L HS HT`: the Robinson–Foulds distance `|ℋ(S) ∆ ℋ(T[L])|`.
* `lcaCluster L H C`: the cluster of the least common ancestor of a set `C` of leaves.

## Main results

* `rfDist_eq_and_mem_internalClusters_iff`: `RF(S, T) = |I(T)| - |I(S)| + 2 |F_T|`, and a cluster
  of a non-root internal node of `S` is one of `T` exactly when it has as many leaves as the
  cluster of its least common ancestor in `T`.

## Implementation notes

The source's trees may have unary nodes ("the term tree refers to a rooted tree"); the hypothesis
that `S` has no unary node is added here, and the hierarchy `HS` builds it in. Both lemmas fail
without it: if the root of `S` has the children `c` and the leaf `d`, `c` has the single child
`u`, and `u` has the leaves `a` and `b` as children, then for `T = ((a, b), d)` we get
`RF(S, T) = 0`, while `|I(T)| - |I(S)| + 2 |F_T| = 1 - 2 + 0 = -1`.

In a rooted tree with no unary node, distinct nodes have distinct clusters, every non-root internal
node has a cluster with at least two elements other than the leaf set, and every such cluster is
the cluster of a non-root internal node. So for its hierarchy `H` of clusters on its leaf set `L`,
`internalClusters L H` is the set `ℋ` of clusters of the non-root internal nodes, as many as these
nodes: the node counts `|I(S)|`, `|I(T)|` and `|F_T|` of the source are numbers of internal
clusters.

For a rooted tree `T` whose leaf set contains `L`, the subtree `T[L]` induced by the leaves in `L`
has no unary node, and its clusters are the nonempty sets `C ∩ L`, for `C` a cluster of `T`; so
`rfDist L HS HT` is the source's distance `|ℋ(S) ∆ ℋ(T[L])|`. The lemmas assume that `S` and `T`
have the same leaf set; then `T[L] = T`.

In a hierarchy, the members containing a nonempty set `C` of leaves form a chain, so the leaves
lying in all of them form the smallest of them, which is a member (the private lemma
`lcaCluster_mem`): the cluster of the least common ancestor of `C`. For the cluster `C` of a node
`u` of `S`, `lcaCluster L HT C` is thus the cluster of `ℳ_{S,T}(u) = lca_T(C)`, the image of `u`
under the LCA mapping.

## References

* M. S. Bansal, J. G. Burleigh, O. Eulenstein and D. Fernández-Baca, *Robinson–Foulds
  supertrees*, Algorithms for Molecular Biology 5 (2010), 18, read in its full text on Europe PMC
  (PMC2846952): section "Basic Notation and Preliminaries", Definition 1 (section "The RF
  Supertree Problem"), and Definition 6 and Lemmas 1 and 2 (section "Structural Properties").
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.RobinsonFouldsLCA

open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)
open scoped symmDiff

variable {α : Type*} [DecidableEq α]

/-- **Clusters of the non-root internal nodes.** For a finite set `L` of leaves and a family `H` of
subsets of `L`, encoding a rooted phylogenetic tree with no unary node and leaf set `L` by its
clusters, the members `C` of `H` with at least two elements and `C ≠ L`. The module notes relate
these members to the non-root internal nodes of the tree.

Source: M. S. Bansal, J. G. Burleigh, O. Eulenstein and D. Fernández-Baca, "Robinson–Foulds
supertrees", Algorithms for Molecular Biology 5 (2010), 18, section "Basic Notation and
Preliminaries" (the set `I(T)` of non-root internal nodes and the set `ℋ(T)` of their
clusters). -/
def internalClusters (L : Finset α) (H : Finset (Finset α)) : Finset (Finset α) :=
  H.filter fun C => 2 ≤ C.card ∧ C ≠ L

/-- **Robinson–Foulds distance of rooted trees.** For a finite set `L` of leaves and families `HS`
and `HT` of sets of leaves, encoding by their clusters a rooted phylogenetic tree `S` with no unary
node and leaf set `L` and a rooted phylogenetic tree `T` whose leaf set contains `L`, the number of
sets with at least two elements other than `L` that belong to exactly one of `HS` and the family of
the sets `C ∩ L`, for `C ∈ HT`: the size of the symmetric difference of `internalClusters L HS` and
`internalClusters L` of that family. It is not normalized by the factor `1 / 2`. The module notes
relate it to the distance `|ℋ(S) ∆ ℋ(T[L])|` of the source, with `T[L]` the subtree of `T` induced
by the leaves in `L`. Compare `Cslib.Bioinformatics.Phylogenetics.Splits.rfDist`, the
Robinson–Foulds distance of unrooted binary trees on the same taxa, which counts each split once.

Source: M. S. Bansal, J. G. Burleigh, O. Eulenstein and D. Fernández-Baca, "Robinson–Foulds
supertrees", Algorithms for Molecular Biology 5 (2010), 18, section "The RF Supertree Problem",
Definition 1, item 1. -/
def rfDist (L : Finset α) (HS HT : Finset (Finset α)) : ℕ :=
  (internalClusters L HS ∆ internalClusters L (HT.image (· ∩ L))).card

/-- **Cluster of the least common ancestor.** For a finite set `L` of leaves, a family `H` of
subsets of `L`, encoding a rooted phylogenetic tree with leaf set `L` by its clusters, and a set
`C ⊆ L` of leaves, the leaves of `L` that lie in every member of `H` containing `C`. The module
notes relate it to the least common ancestor of `C` and to the LCA mapping.

Source: M. S. Bansal, J. G. Burleigh, O. Eulenstein and D. Fernández-Baca, "Robinson–Foulds
supertrees", Algorithms for Molecular Biology 5 (2010), 18, section "Structural Properties",
Definition 6, with the least common ancestor of section "Basic Notation and Preliminaries". -/
def lcaCluster (L : Finset α) (H : Finset (Finset α)) (C : Finset α) : Finset α :=
  L.filter fun x => ∀ D ∈ H, C ⊆ D → x ∈ D

/-- A set of leaves lies in the cluster of its least common ancestor. -/
private theorem subset_lcaCluster {L : Finset α} {H : Finset (Finset α)} {C : Finset α}
    (hCL : C ⊆ L) : C ⊆ lcaCluster L H C := fun _ hx =>
  Finset.mem_filter.mpr ⟨hCL hx, fun _ _ hCD => hCD hx⟩

/-- The least common ancestor of a cluster is its node. -/
private theorem lcaCluster_eq_self {L : Finset α} {H : Finset (Finset α)} (hH : IsHierarchy L H)
    {C : Finset α} (hC : C ∈ H) : lcaCluster L H C = C := by
  refine Finset.Subset.antisymm (fun _ hx => ?_) (subset_lcaCluster (hH.2.1 C hC).2)
  exact (Finset.mem_filter.mp hx).2 C hC subset_rfl

/-- In a hierarchy, the members containing a nonempty set of leaves form a chain, whose smallest
member is the intersection of all of them: the cluster of the least common ancestor is a
cluster. -/
private theorem lcaCluster_mem {L : Finset α} {H : Finset (Finset α)} (hH : IsHierarchy L H)
    {C : Finset α} (hC : C.Nonempty) (hCL : C ⊆ L) : lcaCluster L H C ∈ H := by
  obtain ⟨hL, hsub, -, hnest⟩ := hH
  obtain ⟨m, hm, hmin⟩ := (H.filter (C ⊆ ·)).exists_min_image Finset.card
    ⟨L, Finset.mem_filter.mpr ⟨hL, hCL⟩⟩
  rw [Finset.mem_filter] at hm
  have key : ∀ D ∈ H, C ⊆ D → m ⊆ D := by
    intro D hD hCD
    rcases hnest m hm.1 D hD with h | h | h
    · exact h
    · rw [Finset.eq_of_subset_of_card_le h (hmin D (Finset.mem_filter.mpr ⟨hD, hCD⟩))]
    · obtain ⟨x, hx⟩ := hC
      exact absurd (hCD hx) (Finset.disjoint_left.mp h (hm.2 hx))
  have heq : lcaCluster L H C = m := by
    ext x
    simp only [lcaCluster, Finset.mem_filter]
    exact ⟨fun hx => hx.2 m hm.1 hm.2, fun hx => ⟨(hsub m hm.1).2 hx, fun D hD hCD =>
      key D hD hCD hx⟩⟩
  rw [heq]
  exact hm.1

/-- **Robinson–Foulds distance via the LCA mapping.** Let `S` be a rooted phylogenetic tree with
no unary node and `T` a fully binary rooted tree with the same leaf set `L`, encoded by a
hierarchy `HS` and a binary hierarchy `HT` on `L`. Write `I(S)` and `I(T)` for the sets of
clusters of their non-root internal nodes (`internalClusters`), as many as these nodes, and `F_T`
for the clusters in `I(S)` that are not in `I(T)`. Then:

1. (Lemma 1.) `RF(S, T) = |I(T)| - |I(S)| + 2 |F_T|`, in the integers.
2. (Lemma 2.) For every cluster `C` of a non-root internal node `u` of `S`, `C` is the cluster of a
   non-root internal node of `T` if and only if `|C| = |lcaCluster L HT C|`, the number of leaves
   below the image of `u` under the LCA mapping from `S` to `T`.

Source: M. S. Bansal, J. G. Burleigh, O. Eulenstein and D. Fernández-Baca, "Robinson–Foulds
supertrees", Algorithms for Molecular Biology 5 (2010), 18, section "Structural Properties",
Lemmas 1 and 2, with the distance of Definition 1 and the LCA mapping of Definition 6, for a
supertree `T` (fully binary) and an input tree `S` with the same leaf set. The source's trees may
have unary nodes; the hypothesis that `S` has none, which the hierarchy `HS` builds in, is added
here, as both lemmas fail without it (the module notes give a counterexample). -/
theorem rfDist_eq_and_mem_internalClusters_iff {L : Finset α} {HS HT : Finset (Finset α)}
    (hS : IsHierarchy L HS) (hT : IsBinaryHierarchy L HT) :
    ((rfDist L HS HT : ℤ) = (internalClusters L HT).card - (internalClusters L HS).card +
        2 * ((internalClusters L HS).filter (· ∉ internalClusters L HT)).card) ∧
    ∀ C ∈ internalClusters L HS,
      (C ∈ internalClusters L HT ↔ C.card = (lcaCluster L HT C).card) := by
  have hT' : IsHierarchy L HT :=
    Cslib.Bioinformatics.Phylogenetics.Splits.IsBinaryHierarchy.isHierarchy hT
  refine ⟨?_, fun C hC => ?_⟩
  · have himage : HT.image (· ∩ L) = HT := by
      conv_rhs => rw [← Finset.image_id (s := HT)]
      exact Finset.image_congr fun C hC => Finset.inter_eq_left.mpr (hT'.2.1 C hC).2
    rw [rfDist, himage, Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
      ← Finset.sdiff_eq_filter]
    have h1 := Finset.card_sdiff_add_card_inter (internalClusters L HS) (internalClusters L HT)
    have h2 := Finset.card_sdiff_add_card_inter (internalClusters L HT) (internalClusters L HS)
    rw [Finset.inter_comm] at h2
    push_cast
    omega
  · obtain ⟨hCS, h2C, hCL'⟩ := Finset.mem_filter.mp hC
    have hCL : C ⊆ L := (hS.2.1 C hCS).2
    constructor
    · intro hCT
      rw [lcaCluster_eq_self hT' (Finset.mem_filter.mp hCT).1]
    · intro hcard
      have heq : C = lcaCluster L HT C :=
        Finset.eq_of_subset_of_card_le (subset_lcaCluster hCL) hcard.ge
      have hmem := lcaCluster_mem hT' (Finset.card_pos.mp (by omega)) hCL
      rw [← heq] at hmem
      exact Finset.mem_filter.mpr ⟨hmem, h2C, hCL'⟩

end Domains.Biology.Phylogenetics.RobinsonFouldsLCA
