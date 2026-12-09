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

Distinct nodes of a rooted tree with no unary node have distinct clusters, so the clusters of its
non-root internal nodes are as many as these nodes: the node counts `|I(S)|`, `|I(T)|` and
`|F_T|` of the source are the numbers of internal clusters. The non-root internal nodes of the
leaf-induced subtree `T[L]` of a tree `T` whose leaf set contains `L` have the clusters `C ∩ L`,
for `C` a cluster of `T`, with at least two elements other than `L`. The lemmas assume that `S`
and `T` have the same leaf set; then `T[L] = T`.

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

/-- **Clusters of the non-root internal nodes.** For a rooted phylogenetic tree with no unary node
and leaf set `L`, encoded by its hierarchy `H` of clusters, the clusters of its non-root internal
nodes: the members `C` of `H` with at least two elements and `C ≠ L`. Distinct nodes of such a
tree have distinct clusters, so these clusters are as many as the non-root internal nodes.

Source: M. S. Bansal, J. G. Burleigh, O. Eulenstein and D. Fernández-Baca, "Robinson–Foulds
supertrees", Algorithms for Molecular Biology 5 (2010), 18, section "Basic Notation and
Preliminaries" (the set `I(T)` of non-root internal nodes and the set `ℋ(T)` of their
clusters). -/
def internalClusters (L : Finset α) (H : Finset (Finset α)) : Finset (Finset α) :=
  H.filter fun C => 2 ≤ C.card ∧ C ≠ L

/-- **Robinson–Foulds distance of rooted trees.** For a rooted phylogenetic tree `S` with no unary
node and leaf set `L`, and a rooted phylogenetic tree `T` whose leaf set contains `L`, encoded by
their hierarchies `HS` and `HT` of clusters, the number of sets that are clusters of non-root
internal nodes of one of `S` and `T[L]` but not of both, where `T[L]` is the subtree of `T`
induced by the leaves in `L`: its non-root internal nodes have the clusters `C ∩ L`, for `C` a
cluster of `T`, with at least two elements other than `L`. The distance is not normalized by the
factor `1 / 2`. Compare `Cslib.Bioinformatics.Phylogenetics.Splits.rfDist`, the Robinson–Foulds
distance of unrooted binary trees on the same taxa, counted on their splits.

Source: M. S. Bansal, J. G. Burleigh, O. Eulenstein and D. Fernández-Baca, "Robinson–Foulds
supertrees", Algorithms for Molecular Biology 5 (2010), 18, section "The RF Supertree Problem",
Definition 1, item 1. -/
def rfDist (L : Finset α) (HS HT : Finset (Finset α)) : ℕ :=
  (internalClusters L HS ∆ internalClusters L (HT.image (· ∩ L))).card

/-- **Cluster of the least common ancestor.** For a rooted phylogenetic tree with leaf set `L`,
encoded by its hierarchy `H` of clusters, and a set `C ⊆ L` of leaves, the leaves that lie in
every cluster containing `C`. For nonempty `C` this is the smallest cluster containing `C`, the
cluster of the least common ancestor of `C`; so for a node `u` of another tree, with cluster `C`,
it is the cluster of the image of `u` under the LCA mapping.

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
supertree `T` (fully binary) and an input tree `S` with the same leaf set. -/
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
