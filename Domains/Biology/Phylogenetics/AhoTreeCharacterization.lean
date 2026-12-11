/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The Aho tree characterizes best match graphs

The cluster representation uses
`WantedExt.Biology.AhoTreeCharacterizationWanted.lcaCluster`,
`WantedExt.Biology.AhoTreeCharacterizationWanted.bestMatchGraph`,
`WantedExt.Biology.AhoTreeCharacterizationWanted.Explains`, and
`WantedExt.Biology.AhoTreeCharacterizationWanted.IsBestMatchGraph`.
The BUILD construction uses
`WantedExt.Biology.AhoTreeCharacterizationWanted.informativeTriples`,
`WantedExt.Biology.AhoTreeCharacterizationWanted.ahoGraph`,
`WantedExt.Biology.AhoTreeCharacterizationWanted.ahoComponents`,
`WantedExt.Biology.AhoTreeCharacterizationWanted.build`, and
`WantedExt.Biology.AhoTreeCharacterizationWanted.ahoTree`.
`WantedExt.Biology.AhoTreeCharacterizationWanted.LeastResolved` describes
explaining hierarchies with no redundant inner cluster.
Every best match graph has a least resolved explaining hierarchy, and BUILD
reconstructs any least resolved explaining hierarchy from its informative triples.

## Main results

`WantedExt.Biology.AhoTreeCharacterizationWanted.isBestMatchGraph_iff_ahoTree_explains`
states the characterization and uniqueness of the least resolved explaining hierarchy.

Source: D. Schaller et al., "Corrigendum to 'Best match graphs'", Journal of Mathematical
Biology 82 (2021), 47, Definition 1, Corollary 1, Theorem 1 and corrected Algorithm 1,
https://doi.org/10.1007/s00285-021-01601-6. See also M. Geiß et al., "Best match graphs",
Journal of Mathematical Biology 78 (2019), 2015–2057,
https://doi.org/10.1007/s00285-019-01332-9.
-/

@[expose] public section

namespace WantedExt.Biology.AhoTreeCharacterizationWanted

open Cslib.Bioinformatics.Phylogenetics.Splits

/-- The cluster below the last common ancestor, obtained by intersecting all clusters
containing both leaves. In a hierarchy on all leaves, this is its smallest such cluster. -/
noncomputable def lcaCluster {α : Type*} [Fintype α] [DecidableEq α]
    (H : Finset (Finset α)) (x y : α) : Finset α := by
  classical
  exact Finset.univ.filter fun z => ∀ C ∈ H, x ∈ C → y ∈ C → z ∈ C

/-- The directed best match graph. Cluster inclusion orders ancestors from below to above,
so a best match minimizes the last common ancestor among leaves of the target colour. -/
noncomputable def bestMatchGraph {α : Type*} [Fintype α] [DecidableEq α]
    {S : Type*} (H : Finset (Finset α)) (σ : α → S) : Digraph α where
  Adj x y := σ x ≠ σ y ∧
    ∀ y', σ y' = σ y → lcaCluster H x y ⊆ lcaCluster H x y'

/-- A rooted phylogenetic tree, represented by its clusters, explains the coloured digraph.
Cluster systems allow multifurcations and identify topologies up to labelled isomorphism. -/
def Explains {α : Type*} [Fintype α] [DecidableEq α] {S : Type*}
    (H : Finset (Finset α)) (G : Digraph α) (σ : α → S) : Prop :=
  IsHierarchy Finset.univ H ∧ bestMatchGraph H σ = G

/-- The coloured digraph is explained by some rooted phylogenetic tree. -/
def IsBestMatchGraph {α : Type*} [Fintype α] [DecidableEq α] {S : Type*}
    (G : Digraph α) (σ : α → S) : Prop :=
  ∃ H : Finset (Finset α), Explains H G σ

/-- Informative triples `ab | b'`: distinct leaves, equal target colours different from
`a`'s colour, an arc to `b`, and no arc to `b'`. -/
def informativeTriples {α : Type*} {S : Type*} (G : Digraph α) (σ : α → S) :
    Set (Triplet α) :=
  {t | t.x ≠ t.y ∧ t.x ≠ t.z ∧ t.y ≠ t.z ∧
    σ t.x ≠ σ t.y ∧ σ t.y = σ t.z ∧ G.Adj t.x t.y ∧ ¬ G.Adj t.x t.z}

/-- The undirected Aho graph on the current leaf subset: join the closer pair of each
triple whose three leaves lie in that subset. Vertices outside it are isolated. -/
def ahoGraph {α : Type*} [DecidableEq α] (R : Set (Triplet α)) (C : Finset α) :
    SimpleGraph α :=
  SimpleGraph.fromRel fun x y =>
    {x, y} ⊆ C ∧ ∃ t ∈ R, t.x = x ∧ t.y = y ∧ t.z ∈ C

/-- All connected components of the restricted Aho graph, with duplicates removed. -/
noncomputable def ahoComponents {α : Type*} [DecidableEq α]
    (R : Set (Triplet α)) (C : Finset α) : Finset (Finset α) := by
  classical
  exact C.image fun x => C.filter fun y => (ahoGraph R C).Reachable x y

/-- BUILD with a recursion budget. A singleton returns a leaf; a larger subset must split
into at least two connected components, and every recursive call must succeed. -/
noncomputable def build {α : Type*} [DecidableEq α] :
    ℕ → Set (Triplet α) → Finset α → Option (Finset (Finset α))
  | 0, _, _ => none
  | k + 1, R, C => by
      classical
      exact if C.Nonempty then
        if C.card = 1 then some {C}
        else
          let parts := ahoComponents R C
          if 1 < parts.card ∧ ∀ D ∈ parts, (build k R D).isSome then
            some (insert C (parts.biUnion fun D => (build k R D).getD ∅))
          else none
      else none

/-- The canonical, possibly multifurcating Aho tree, or failure. The leaf count bounds
recursion because every successful split strictly decreases the size of each part. -/
noncomputable def ahoTree {α : Type*} [Fintype α] [DecidableEq α]
    (R : Set (Triplet α)) : Option (Finset (Finset α)) :=
  build (Fintype.card α) R Finset.univ

/-- An explaining tree is least resolved when contracting any inner edge changes its
best match graph. Contraction deletes exactly one non-root, non-singleton cluster. -/
def LeastResolved {α : Type*} [Fintype α] [DecidableEq α] {S : Type*}
    (H : Finset (Finset α)) (G : Digraph α) (σ : α → S) : Prop :=
  Explains H G σ ∧ ∀ C ∈ H, 1 < C.card → C ≠ Finset.univ →
    bestMatchGraph (H.erase C) σ ≠ G

private theorem left_mem_lcaCluster {α : Type*} [Fintype α] [DecidableEq α]
    (H : Finset (Finset α)) (x y : α) : x ∈ lcaCluster H x y := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ hx _ => hx⟩

private theorem right_mem_lcaCluster {α : Type*} [Fintype α] [DecidableEq α]
    (H : Finset (Finset α)) (x y : α) : y ∈ lcaCluster H x y := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ hy => hy⟩

private theorem lcaCluster_subset {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (Finset α)} {C : Finset α} {x y : α}
    (hC : C ∈ H) (hx : x ∈ C) (hy : y ∈ C) : lcaCluster H x y ⊆ C := by
  classical
  intro z hz
  exact (Finset.mem_filter.mp hz).2 C hC hx hy

private theorem lcaCluster_mem {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (Finset α)} (hH : IsHierarchy Finset.univ H) (x y : α) :
    lcaCluster H x y ∈ H := by
  classical
  have hne : (H.filter fun C => x ∈ C ∧ y ∈ C).Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨hH.1, Finset.mem_univ _, Finset.mem_univ _⟩⟩
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  obtain ⟨hCH, hxC, hyC⟩ := Finset.mem_filter.mp hC
  have hCD : ∀ D ∈ H, x ∈ D → y ∈ D → C ⊆ D := by
    intro D hD hxD hyD
    rcases hH.2.2.2 C hCH D hD with h | h | h
    · exact h
    · have heq : D = C := Finset.eq_of_subset_of_card_le h
        (hmin D (Finset.mem_filter.mpr ⟨hD, hxD, hyD⟩))
      exact heq ▸ Finset.Subset.refl _
    · exact False.elim (Finset.disjoint_left.mp h hxC hxD)
  have heq : lcaCluster H x y = C := by
    apply Finset.Subset.antisymm (lcaCluster_subset hCH hxC hyC)
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun D hD hxD hyD => hCD D hD hxD hyD hz⟩
  exact heq.symm ▸ hCH

/-- In a hierarchy on the full finite leaf set, the LCA cluster of two leaves belongs to
that hierarchy, contains both leaves, and is contained in every cluster containing both.
The two leaves need not be distinct.

Sources: Schaller et al., *Indirect identification of horizontal gene transfer* (2021),
Section 2, least-common-ancestor definition, https://doi.org/10.1007/s00285-021-01631-0. -/
theorem lca_spec {α : Type*} [Fintype α] [DecidableEq α] {H : Finset (Finset α)}
    (hH : IsHierarchy Finset.univ H) (x y : α) :
    lcaCluster H x y ∈ H ∧ x ∈ lcaCluster H x y ∧ y ∈ lcaCluster H x y ∧
      ∀ C ∈ H, x ∈ C → y ∈ C → lcaCluster H x y ⊆ C :=
  ⟨lcaCluster_mem hH x y, left_mem_lcaCluster H x y, right_mem_lcaCluster H x y,
    fun _ hC hx hy => lcaCluster_subset hC hx hy⟩

private theorem displays_informativeTriples {α : Type*} [Fintype α] [DecidableEq α]
    {S : Type*} {H : Finset (Finset α)} {G : Digraph α} {σ : α → S}
    (hH : Explains H G σ) {t : Triplet α} (ht : t ∈ informativeTriples G σ) :
    DisplaysTriplet H t := by
  classical
  obtain ⟨_, _, _, hxy, hyz, hxyG, hxzG⟩ := ht
  rw [← hH.2] at hxyG hxzG
  have hz : t.z ∉ lcaCluster H t.x t.y := by
    intro hz
    apply hxzG
    refine ⟨?_, ?_⟩
    · exact hyz ▸ hxy
    · intro y' hy'
      exact (lcaCluster_subset (lcaCluster_mem hH.1 t.x t.y)
        (left_mem_lcaCluster H t.x t.y) hz).trans (hxyG.2 y' (hy'.trans hyz.symm))
  exact ⟨lcaCluster H t.x t.y, lcaCluster_mem hH.1 t.x t.y,
    left_mem_lcaCluster H t.x t.y, right_mem_lcaCluster H t.x t.y, hz⟩

private theorem lcaCluster_mono {α : Type*} [Fintype α] [DecidableEq α]
    {H H' : Finset (Finset α)} (h : H' ⊆ H) (x y : α) :
    lcaCluster H x y ⊆ lcaCluster H' x y := by
  classical
  intro z hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun C hC hx hy => (Finset.mem_filter.mp hz).2 C (h hC) hx hy⟩

private theorem bestMatchGraph_mono {α : Type*} [Fintype α] [DecidableEq α]
    {S : Type*} {H H' : Finset (Finset α)} (h : H' ⊆ H) (σ : α → S)
    {x y : α} (hxy : (bestMatchGraph H σ).Adj x y) :
    (bestMatchGraph H' σ).Adj x y := by
  classical
  refine ⟨hxy.1, ?_⟩
  intro y' hy' z hz
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro C hC hxC hy'C
  have hyC : y ∈ C := lcaCluster_subset (h hC) hxC hy'C
    (hxy.2 y' hy' (right_mem_lcaCluster H x y))
  exact (Finset.mem_filter.mp hz).2 C hC hxC hyC

private theorem adj_of_lcaCluster_subset {α : Type*} [Fintype α] [DecidableEq α]
    {S : Type*} {H : Finset (Finset α)} {σ : α → S} {x b y : α}
    (hb : (bestMatchGraph H σ).Adj x b) (hy : σ y = σ b)
    (hsub : lcaCluster H x y ⊆ lcaCluster H x b) :
    (bestMatchGraph H σ).Adj x y := by
  refine ⟨hy.symm ▸ hb.1, ?_⟩
  intro y' hy'
  exact hsub.trans (hb.2 y' (hy'.trans hy))

private theorem exists_bestMatch {α : Type*} [Fintype α] [DecidableEq α]
    {S : Type*} {H : Finset (Finset α)} (hH : IsHierarchy Finset.univ H)
    (σ : α → S) (x b : α) (hxb : σ x ≠ σ b) :
    ∃ y : α, σ y = σ b ∧ (bestMatchGraph H σ).Adj x y := by
  classical
  have hne : (Finset.univ.filter fun y => σ y = σ b).Nonempty :=
    ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image _ (fun y => (lcaCluster H x y).card) hne
  have hyb := (Finset.mem_filter.mp hy).2
  refine ⟨y, hyb, hyb.symm ▸ hxb, ?_⟩
  intro y' hy'
  rcases hH.2.2.2 _ (lcaCluster_mem hH x y) _ (lcaCluster_mem hH x y') with h | h | h
  · exact h
  · have heq : lcaCluster H x y' = lcaCluster H x y :=
      Finset.eq_of_subset_of_card_le h
        (hmin y' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'.trans hyb⟩))
    exact heq ▸ Finset.Subset.refl _
  · exact False.elim (Finset.disjoint_left.mp h
      (left_mem_lcaCluster H x y) (left_mem_lcaCluster H x y'))

private theorem hierarchy_erase {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (Finset α)} (hH : IsHierarchy Finset.univ H) {C : Finset α}
    (hcard : 1 < C.card) (hroot : C ≠ Finset.univ) :
    IsHierarchy Finset.univ (H.erase C) := by
  classical
  refine ⟨Finset.mem_erase.mpr ⟨hroot.symm, hH.1⟩, ?_, ?_, ?_⟩
  · intro D hD
    exact hH.2.1 D (Finset.mem_of_mem_erase hD)
  · intro x hx
    refine Finset.mem_erase.mpr ⟨?_, hH.2.2.1 x hx⟩
    intro heq
    have : C.card = 1 := by rw [← heq, Finset.card_singleton]
    omega
  · intro D hD E hE
    exact hH.2.2.2 D (Finset.mem_of_mem_erase hD) E (Finset.mem_of_mem_erase hE)

private theorem exists_leastResolved {α : Type*} [Fintype α] [DecidableEq α]
    {S : Type*} {G : Digraph α} {σ : α → S} (hG : IsBestMatchGraph G σ) :
    ∃ H : Finset (Finset α), LeastResolved H G σ := by
  classical
  obtain ⟨H₀, hH₀⟩ := hG
  have hne : (Finset.univ.filter fun H : Finset (Finset α) => Explains H G σ).Nonempty :=
    ⟨H₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH₀⟩⟩
  obtain ⟨H, hH, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  have hEx := (Finset.mem_filter.mp hH).2
  refine ⟨H, hEx, ?_⟩
  intro C hC hcard hroot heq
  have herase : Explains (H.erase C) G σ := ⟨hierarchy_erase hEx.1 hcard hroot, heq⟩
  have hle := hmin (H.erase C) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, herase⟩)
  have hlt : (H.erase C).card < H.card := Finset.card_lt_card (Finset.erase_ssubset hC)
  exact (Nat.not_le_of_lt hlt) hle

private noncomputable def childClusters {α : Type*} [DecidableEq α]
    (H : Finset (Finset α)) (C : Finset α) : Finset (Finset α) := by
  classical
  exact H.filter fun D => D ⊂ C ∧ ∀ E ∈ H, D ⊂ E → E ⊆ C → E = C

private theorem mem_childClusters {α : Type*} [DecidableEq α]
    {H : Finset (Finset α)} {C D : Finset α} :
    D ∈ childClusters H C ↔ D ∈ H ∧ D ⊂ C ∧ ∀ E ∈ H, D ⊂ E → E ⊆ C → E = C := by
  classical
  exact Finset.mem_filter

private theorem exists_child_superset {α : Type*} [DecidableEq α]
    {H : Finset (Finset α)} {D C : Finset α} (hD : D ∈ H) (hDC : D ⊂ C) :
    ∃ E ∈ childClusters H C, D ⊆ E := by
  classical
  have hne : (H.filter fun E => D ⊆ E ∧ E ⊂ C).Nonempty :=
    ⟨D, Finset.mem_filter.mpr ⟨hD, Finset.Subset.refl _, hDC⟩⟩
  obtain ⟨E, hE, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  obtain ⟨hEH, hDE, hEC⟩ := Finset.mem_filter.mp hE
  refine ⟨E, mem_childClusters.mpr ⟨hEH, hEC, ?_⟩, hDE⟩
  intro F hF hEF hFC
  by_contra hneFC
  have hFC' : F ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨hFC, hneFC⟩
  have hle := hmax F (Finset.mem_filter.mpr ⟨hF, hDE.trans hEF.subset, hFC'⟩)
  exact (Nat.not_le_of_lt (Finset.card_lt_card hEF)) hle

private theorem child_cover_univ {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (Finset α)} (hH : IsHierarchy Finset.univ H) {C : Finset α}
    (hcard : 1 < C.card) {x : α} (hx : x ∈ C) :
    ∃ D ∈ childClusters H C, x ∈ D := by
  classical
  have hsub : {x} ⊂ C := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.singleton_subset_iff.mpr hx, by
      intro heq
      have : C.card = 1 := by rw [← heq, Finset.card_singleton]
      omega⟩
  obtain ⟨D, hD, hsubD⟩ := exists_child_superset (hH.2.2.1 x (Finset.mem_univ _)) hsub
  exact ⟨D, hD, hsubD (Finset.mem_singleton_self _)⟩

private theorem child_card {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (Finset α)} (hH : IsHierarchy Finset.univ H) {C : Finset α}
    (hC : C ∈ H) (hcard : 1 < C.card) : 1 < (childClusters H C).card := by
  classical
  obtain ⟨x, hx⟩ := (hH.2.1 C hC).1
  obtain ⟨D, hD, hxD⟩ := child_cover_univ hH hcard hx
  have hDC := (mem_childClusters.mp hD).2.1
  obtain ⟨y, hy, hyD⟩ := Finset.exists_of_ssubset hDC
  obtain ⟨E, hE, hyE⟩ := child_cover_univ hH hcard hy
  apply Finset.one_lt_card.mpr
  exact ⟨D, hD, E, hE, fun heq => hyD (heq.symm ▸ hyE)⟩

private theorem essential_cluster_witness {α : Type*} [Fintype α] [DecidableEq α]
    {S : Type*} {H : Finset (Finset α)} {G : Digraph α} {σ : α → S}
    (hL : LeastResolved H G σ) {D C : Finset α} (hD : D ∈ H) (hcard : 1 < D.card)
    (hC : C ∈ H) (hDC : D ⊂ C) :
    ∃ x b y : α, x ∈ D ∧ b ∈ D ∧ y ∈ C ∧ y ∉ D ∧
      σ y = σ b ∧ G.Adj x b ∧ ¬ G.Adj x y ∧ lcaCluster H x b = D := by
  classical
  have hroot : D ≠ Finset.univ := by
    intro heq
    have hCD : C ⊆ D := heq.symm ▸ Finset.subset_univ C
    exact hDC.ne (Finset.Subset.antisymm hDC.subset hCD)
  have hneq := hL.2 D hD hcard hroot
  have hmono : ∀ x y, G.Adj x y → (bestMatchGraph (H.erase D) σ).Adj x y := by
    intro x y hxy
    rw [← hL.1.2] at hxy
    exact bestMatchGraph_mono (Finset.erase_subset _ _) σ hxy
  have hnew : ∃ x y, (bestMatchGraph (H.erase D) σ).Adj x y ∧ ¬ G.Adj x y := by
    by_contra h
    push Not at h
    apply hneq
    apply Digraph.ext
    funext x y
    exact propext ⟨h x y, hmono x y⟩
  obtain ⟨x, y, hxy, hxyG⟩ := hnew
  obtain ⟨b, hbcol, hxb⟩ := exists_bestMatch hL.1.1 σ x y hxy.1
  have hxbG : G.Adj x b := by simpa only [hL.1.2] using hxb
  have heq : lcaCluster H x b = D := by
    by_contra hne
    have hP : lcaCluster H x b ∈ H.erase D :=
      Finset.mem_erase.mpr ⟨hne, lcaCluster_mem hL.1.1 x b⟩
    have hsub : lcaCluster H x y ⊆ lcaCluster H x b :=
      (lcaCluster_mono (Finset.erase_subset _ _) x y).trans
        ((hxy.2 b hbcol).trans (lcaCluster_subset hP
          (left_mem_lcaCluster H x b) (right_mem_lcaCluster H x b)))
    exact hxyG (by simpa only [hL.1.2] using adj_of_lcaCluster_subset hxb hbcol.symm hsub)
  have hxD : x ∈ D := heq ▸ left_mem_lcaCluster H x b
  have hbD : b ∈ D := heq ▸ right_mem_lcaCluster H x b
  have hyD : y ∉ D := by
    intro hyD
    have hsub : lcaCluster H x y ⊆ lcaCluster H x b :=
      heq.symm ▸ lcaCluster_subset hD hxD hyD
    exact hxyG (by simpa only [hL.1.2] using adj_of_lcaCluster_subset hxb hbcol.symm hsub)
  have hCerase : C ∈ H.erase D := Finset.mem_erase.mpr ⟨hDC.ne.symm, hC⟩
  have hyC : y ∈ C := (hxy.2 b hbcol).trans
    (lcaCluster_subset hCerase (hDC.subset hxD) (hDC.subset hbD))
      (right_mem_lcaCluster (H.erase D) x y)
  exact ⟨x, b, y, hxD, hbD, hyC, hyD, hbcol.symm, hxbG, hxyG, heq⟩

private theorem ahoGraph_adj_of_informative {α : Type*} [DecidableEq α]
    {S : Type*} {G : Digraph α} {σ : α → S} {C : Finset α} {x b y : α}
    (hx : x ∈ C) (hb : b ∈ C) (hy : y ∈ C)
    (hxb : G.Adj x b) (hxy : ¬ G.Adj x y) (hcol : σ b = σ y)
    (hcolour : σ x ≠ σ b) (hby : b ≠ y) :
    (ahoGraph (informativeTriples G σ) C).Adj x b := by
  have hne : x ≠ b := fun heq => hcolour (congrArg σ heq)
  have hxyn : x ≠ y := fun heq => hcolour ((congrArg σ heq).trans hcol.symm)
  simp only [ahoGraph, SimpleGraph.fromRel_adj, Finset.insert_subset_iff,
    Finset.singleton_subset_iff, and_assoc]
  exact ⟨hne, Or.inl ⟨hx, hb,
    ⟨⟨x, b, y⟩, ⟨hne, hxyn, hby, hcolour, hcol, hxb, hxy⟩, rfl, rfl, hy⟩⟩⟩

private theorem essential_cluster_connected {α : Type*} [Fintype α] [DecidableEq α]
    {S : Type*} {H : Finset (Finset α)} {G : Digraph α} {σ : α → S}
    (hL : LeastResolved H G σ) {D C : Finset α} (hD : D ∈ H)
    (hC : C ∈ H) (hDC : D ⊂ C) {u v : α} (hu : u ∈ D) (hv : v ∈ D) :
    (ahoGraph (informativeTriples G σ) C).Reachable u v := by
  classical
  by_cases hcard : 1 < D.card
  · obtain ⟨x, b, y, hxD, hbD, hyC, hyD, hyb, hxb, hxy, heq⟩ :=
      essential_cluster_witness hL hD hcard hC hDC
    have hxb' : (bestMatchGraph H σ).Adj x b := by simpa only [hL.1.2] using hxb
    have to_target : ∀ w ∈ D, σ w = σ b →
        (ahoGraph (informativeTriples G σ) C).Reachable x w := by
      intro w hw hwb
      have hxw' := adj_of_lcaCluster_subset hxb' hwb
        (heq.symm ▸ lcaCluster_subset hD hxD hw)
      have hxw : G.Adj x w := by simpa only [hL.1.2] using hxw'
      exact (ahoGraph_adj_of_informative (hDC.subset hxD) (hDC.subset hw) hyC
        hxw hxy (hwb.trans hyb.symm) hxw'.1 (fun hwy => hyD (hwy ▸ hw))).reachable
    have to_all : ∀ w ∈ D, (ahoGraph (informativeTriples G σ) C).Reachable x w := by
      intro w hw
      by_cases hwb : σ w = σ b
      · exact to_target w hw hwb
      · obtain ⟨b', hb'col, hwb'⟩ := exists_bestMatch hL.1.1 σ w b hwb
        have hsub : lcaCluster H w b' ⊆ D :=
          (hwb'.2 b hb'col.symm).trans (lcaCluster_subset hD hw hbD)
        have hb'D : b' ∈ D := hsub (right_mem_lcaCluster H w b')
        have hwy : ¬ G.Adj w y := by
          intro hwy
          rw [← hL.1.2] at hwy
          exact hyD (hsub (hwy.2 b' (hb'col.trans hyb.symm)
            (right_mem_lcaCluster H w y)))
        have hwb'G : G.Adj w b' := by simpa only [hL.1.2] using hwb'
        have hedge := ahoGraph_adj_of_informative (hDC.subset hw) (hDC.subset hb'D) hyC
          hwb'G hwy (hb'col.trans hyb.symm) hwb'.1 (fun heq => hyD (heq ▸ hb'D))
        exact (to_target b' hb'D hb'col).trans hedge.symm.reachable
    exact (to_all u hu).symm.trans (to_all v hv)
  · have heq : u = v := Finset.card_le_one.mp (by omega) u hu v hv
    subst v
    exact SimpleGraph.Reachable.refl _

private theorem cluster_subset_child {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (Finset α)} (hH : IsHierarchy Finset.univ H) {D C E : Finset α}
    (hD : D ∈ childClusters H C) (hE : E ∈ H) (hEC : E ⊂ C)
    {x : α} (hxD : x ∈ D) (hxE : x ∈ E) : E ⊆ D := by
  classical
  obtain ⟨hDH, _, hmax⟩ := mem_childClusters.mp hD
  rcases hH.2.2.2 E hE D hDH with h | h | h
  · exact h
  · by_cases heq : D = E
    · exact heq.symm ▸ Finset.Subset.refl _
    · have hDE : D ⊂ E := Finset.ssubset_iff_subset_ne.mpr ⟨h, heq⟩
      exact False.elim (hEC.ne (hmax E hE hDE hEC.subset))
  · exact False.elim (Finset.disjoint_left.mp h hxE hxD)

private theorem same_child_of_display_cluster {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (Finset α)} (hH : IsHierarchy Finset.univ H) {D C E : Finset α}
    (hC : C ∈ H) (hD : D ∈ childClusters H C) (hE : E ∈ H)
    {x y z : α} (hxC : x ∈ C) (hzC : z ∈ C)
    (hxE : x ∈ E) (hyE : y ∈ E) (hzE : z ∉ E) (hxD : x ∈ D) : y ∈ D := by
  classical
  have hEC : E ⊂ C := by
    rcases hH.2.2.2 E hE C hC with h | h | h
    · exact Finset.ssubset_iff_subset_ne.mpr ⟨h, fun heq => hzE (heq.symm ▸ hzC)⟩
    · exact False.elim (hzE (h hzC))
    · exact False.elim (Finset.disjoint_left.mp h hxE hxC)
  exact cluster_subset_child hH hD hE hEC hxD hxE hyE

private theorem ahoGraph_edge_child {α : Type*} [Fintype α] [DecidableEq α]
    {S : Type*} {H : Finset (Finset α)} {G : Digraph α} {σ : α → S}
    (hEx : Explains H G σ) {D C : Finset α} (hC : C ∈ H)
    (hD : D ∈ childClusters H C) {x y : α}
    (hxy : (ahoGraph (informativeTriples G σ) C).Adj x y) (hxD : x ∈ D) : y ∈ D := by
  classical
  simp only [ahoGraph, SimpleGraph.fromRel_adj, Finset.insert_subset_iff,
    Finset.singleton_subset_iff, and_assoc] at hxy
  rcases hxy.2 with ⟨hxC, _, t, ht, htx, hty, htz⟩ | ⟨_, hxC, t, ht, htx, hty, htz⟩
  · obtain ⟨E, hE, hxE, hyE, hzE⟩ := displays_informativeTriples hEx ht
    exact same_child_of_display_cluster hEx.1 hC hD hE hxC htz
      (htx ▸ hxE) (hty ▸ hyE) hzE hxD
  · obtain ⟨E, hE, hyE, hxE, hzE⟩ := displays_informativeTriples hEx ht
    exact same_child_of_display_cluster hEx.1 hC hD hE hxC htz
      (hty ▸ hxE) (htx ▸ hyE) hzE hxD

private theorem ahoGraph_reachable_child {α : Type*} [Fintype α] [DecidableEq α]
    {S : Type*} {H : Finset (Finset α)} {G : Digraph α} {σ : α → S}
    (hEx : Explains H G σ) {D C : Finset α} (hC : C ∈ H)
    (hD : D ∈ childClusters H C) {x y : α}
    (hxy : (ahoGraph (informativeTriples G σ) C).Reachable x y) (hxD : x ∈ D) : y ∈ D := by
  obtain ⟨p⟩ := hxy
  revert hxD
  induction p with
  | nil => exact id
  | @cons a b c hab p ih =>
    intro ha
    exact ih (ahoGraph_edge_child hEx hC hD hab ha)

open scoped Classical in
private theorem component_eq_child {α : Type*} [Fintype α] [DecidableEq α]
    {S : Type*} {H : Finset (Finset α)} {G : Digraph α} {σ : α → S}
    (hL : LeastResolved H G σ) {D C : Finset α} (hC : C ∈ H)
    (hD : D ∈ childClusters H C) {x : α} (hxD : x ∈ D) :
    (C.filter fun y => (ahoGraph (informativeTriples G σ) C).Reachable x y) = D := by
  classical
  obtain ⟨hDH, hDC, _⟩ := mem_childClusters.mp hD
  ext y
  simp only [Finset.mem_filter]
  constructor
  · intro hy
    exact ahoGraph_reachable_child hL.1 hC hD hy.2 hxD
  · intro hyD
    exact ⟨hDC.subset hyD, essential_cluster_connected hL hDH hC hDC hxD hyD⟩

private theorem ahoComponents_eq_children {α : Type*} [Fintype α] [DecidableEq α]
    {S : Type*} {H : Finset (Finset α)} {G : Digraph α} {σ : α → S}
    (hL : LeastResolved H G σ) {C : Finset α} (hC : C ∈ H) (hcard : 1 < C.card) :
    ahoComponents (informativeTriples G σ) C = childClusters H C := by
  classical
  unfold ahoComponents
  apply Finset.Subset.antisymm
  · intro D hD
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨E, hE, hxE⟩ := child_cover_univ hL.1.1 hcard hx
    exact (component_eq_child hL hC hE hxE).symm ▸ hE
  · intro D hD
    obtain ⟨hDH, hDC, _⟩ := mem_childClusters.mp hD
    obtain ⟨x, hx⟩ := (hL.1.1.2.1 D hDH).1
    exact Finset.mem_image.mpr ⟨x, hDC.subset hx, component_eq_child hL hC hD hx⟩

private theorem subclusters_singleton {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (Finset α)} (hH : IsHierarchy Finset.univ H) {C : Finset α}
    (hC : C ∈ H) (hcard : C.card = 1) : (H.filter fun D => D ⊆ C) = {C} := by
  classical
  ext D
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hD, hDC⟩
    apply Finset.eq_of_subset_of_card_le hDC
    have hpos := (hH.2.1 D hD).1.card_pos
    omega
  · rintro rfl
    exact ⟨hC, Finset.Subset.refl _⟩

private theorem subclusters_split {α : Type*} [DecidableEq α]
    {H : Finset (Finset α)} {C : Finset α} (hC : C ∈ H) :
    insert C ((childClusters H C).biUnion fun D => H.filter fun E => E ⊆ D) =
      H.filter fun E => E ⊆ C := by
  classical
  ext E
  simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro (rfl | ⟨D, hD, hE, hED⟩)
    · exact ⟨hC, Finset.Subset.refl _⟩
    · exact ⟨hE, hED.trans (mem_childClusters.mp hD).2.1.subset⟩
  · rintro ⟨hE, hEC⟩
    by_cases heq : E = C
    · exact Or.inl heq
    · obtain ⟨D, hD, hED⟩ := exists_child_superset hE
        (Finset.ssubset_iff_subset_ne.mpr ⟨hEC, heq⟩)
      exact Or.inr ⟨D, hD, hE, hED⟩

private theorem build_eq_subclusters {α : Type*} [Fintype α] [DecidableEq α]
    {S : Type*} {H : Finset (Finset α)} {G : Digraph α} {σ : α → S}
    (hL : LeastResolved H G σ) (k : ℕ) {C : Finset α}
    (hC : C ∈ H) (hne : C.Nonempty) (hbudget : C.card ≤ k) :
    build k (informativeTriples G σ) C = some (H.filter fun D => D ⊆ C) := by
  classical
  induction k generalizing C with
  | zero =>
    have hpos := hne.card_pos
    omega
  | succ k ih =>
    by_cases hsingle : C.card = 1
    · rw [subclusters_singleton hL.1.1 hC hsingle]
      simp only [build, ite_eq_left hne, ite_eq_left hsingle]
    · have hcard : 1 < C.card := by have := hne.card_pos; omega
      have hparts := ahoComponents_eq_children hL hC hcard
      have hrec : ∀ D ∈ ahoComponents (informativeTriples G σ) C,
          build k (informativeTriples G σ) D = some (H.filter fun E => E ⊆ D) := by
        intro D hD
        rw [hparts] at hD
        obtain ⟨hDH, hDC, _⟩ := mem_childClusters.mp hD
        have hlt := Finset.card_lt_card hDC
        exact ih hDH (hL.1.1.2.1 D hDH).1 (by omega)
      have hsuccess : 1 < (ahoComponents (informativeTriples G σ) C).card ∧
          ∀ D ∈ ahoComponents (informativeTriples G σ) C,
            (build k (informativeTriples G σ) D).isSome := by
        refine ⟨hparts.symm ▸ child_card hL.1.1 hC hcard, ?_⟩
        intro D hD
        rw [hrec D hD]
        rfl
      have hbi : (ahoComponents (informativeTriples G σ) C).biUnion
          (fun D => (build k (informativeTriples G σ) D).getD ∅) =
          (ahoComponents (informativeTriples G σ) C).biUnion
            (fun D => H.filter fun E => E ⊆ D) := by
        apply Finset.biUnion_congr rfl
        intro D hD
        rw [hrec D hD]
        rfl
      simp only [build, ite_eq_left hne, ite_eq_right hsingle]
      rw [ite_eq_left hsuccess]
      congr 1
      rw [hbi, hparts]
      exact subclusters_split hC

private theorem ahoTree_eq_of_leastResolved {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {S : Type*} {H : Finset (Finset α)} {G : Digraph α} {σ : α → S}
    (hL : LeastResolved H G σ) : ahoTree (informativeTriples G σ) = some H := by
  simpa [ahoTree] using
    build_eq_subclusters hL (Fintype.card α) hL.1.1.1 Finset.univ_nonempty (by simp)

/-- A finite nonempty vertex-coloured digraph with exactly `n` used colours is an
`n`-coloured best match graph if and only if BUILD succeeds on its informative triples
and the resulting Aho tree explains exactly that digraph. Moreover, for a best match
graph, this Aho tree is its unique least resolved explaining tree, up to root- and
leaf-label-preserving isomorphism (equality of cluster systems here). No connectedness
assumption is imposed. Finiteness, nonemptiness and surjective colouring make explicit
the finite leaf-coloured phylogenetic-tree setting of the source.

Source: D. Schaller et al., "Corrigendum to 'Best match graphs'", Journal of Mathematical
Biology 82 (2021), 47, Definition 1, Corollary 1, Theorem 1 and corrected Algorithm 1,
https://doi.org/10.1007/s00285-021-01601-6. See also M. Geiß et al., "Best match graphs",
Journal of Mathematical Biology 78 (2019), 2015–2057,
https://doi.org/10.1007/s00285-019-01332-9. -/
public theorem isBestMatchGraph_iff_ahoTree_explains
    (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (n : ℕ) (G : Digraph α) (σ : α → Fin n) (hσ : Function.Surjective σ) :
    (IsBestMatchGraph G σ ↔
      ∃ H : Finset (Finset α),
        ahoTree (informativeTriples G σ) = some H ∧ Explains H G σ) ∧
    (IsBestMatchGraph G σ →
      ∃ H : Finset (Finset α), ahoTree (informativeTriples G σ) = some H ∧
        LeastResolved H G σ ∧
        ∀ H' : Finset (Finset α), LeastResolved H' G σ → H' = H) := by
  have _ := hσ
  constructor
  · constructor
    · intro hG
      obtain ⟨H, hH⟩ := exists_leastResolved hG
      exact ⟨H, ahoTree_eq_of_leastResolved hH, hH.1⟩
    · rintro ⟨H, _, hH⟩
      exact ⟨H, hH⟩
  · intro hG
    obtain ⟨H, hH⟩ := exists_leastResolved hG
    refine ⟨H, ahoTree_eq_of_leastResolved hH, hH, ?_⟩
    intro H' hH'
    have heq := ahoTree_eq_of_leastResolved hH'
    rw [ahoTree_eq_of_leastResolved hH] at heq
    exact Option.some.inj heq.symm

end WantedExt.Biology.AhoTreeCharacterizationWanted
