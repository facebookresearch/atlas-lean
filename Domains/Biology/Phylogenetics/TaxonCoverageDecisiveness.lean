/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
import Mathlib.Tactic.Linarith

/-! # Phylogenetic decisiveness of taxon coverage

When the loci of a phylogenomic data set cover only some of the taxa, what they can recover
about the species tree $T$ are its induced subtrees $T|_{Y_j}$ on the taxa $Y_j$ of each locus. A
pattern of taxon coverage $Y_1, \dots, Y_k$ is decisive for all trees if these induced subtrees
determine every binary phylogenetic $X$-tree (`IsDecisive`), and decisive for a tree $T$ if they
determine $T$ among the binary trees (`IsDecisiveFor`); a pattern is decisive for all trees exactly
when it is decisive for every tree (`isDecisive_iff_forall_isDecisiveFor`).

## Main results

- `exists_inter_nonempty_of_isDecisive`: a pattern decisive for all trees meets every partition of
  $X$ into four nonempty blocks: some locus has a taxon in each block.
- `exists_subset_of_isDecisive`: if $X$ has at least four taxa, every set of three taxa of a
  pattern decisive for all trees lies in some locus.
- `isDecisive_of_forall_subset`: if $X$ has at least four taxa and every set of four taxa
  containing a fixed taxon $x_0$ lies in some locus, the pattern is decisive for all trees.
- `choose_three_le_sum_of_isDecisive`: if $X$ has $n \ge 4$ taxa and the pattern is decisive for
  all trees, then $\sum_j \binom{n_j}{3} \ge \binom{n}{3}$ with $n_j = |Y_j|$; if every locus has
  at most $m$ taxa, then $k \binom{m}{3} \ge \binom{n}{3}$; and if every locus has four taxa, then
  $4k \ge \binom{n}{3}$.

## Notes

Trees are `UnrootedBinaryTree X`, equal when isomorphic (`UnrootedBinaryTree.Iso`). For a set $Y$
of at least two taxa, the induced subtree $T|_Y$ (`induced`) is built from the clusters of $T$ seen
from the leaf of a taxon $a \in Y$: their nonempty restrictions to $Y$ form a binary hierarchy,
the clusters, seen from the leaf of $a$, of a tree on $Y$. Its splits are the restrictions to $Y$
of the splits of $T$ with both sides nonempty. The source defines $T|_Y$ as the tree obtained from
the minimal subtree of $T$ connecting $Y$ by suppressing its vertices of degree two, which has these
splits. The identification with the suppressed hull is proved in the `InducedPartitionTree` module.
A set of fewer than two taxa carries no binary phylogenetic tree, and the condition
$T|_Y = T'|_Y$ is then taken to hold.

Decisiveness compares binary trees only. In the source, a pattern is decisive for a tree $T$ when
$T|_{Y_1}, \dots, T|_{Y_k}$ define $T$: $X$ is the union of $Y_1, \dots, Y_k$, and $T$ is the only
phylogenetic $X$-tree, binary or not, that displays them, that is, whose own induced subtrees equal
or refine them. For a binary tree $T$ on $n \ge 4$ taxa the two conditions agree: a tree that is not
binary and displays them has two binary refinements that do, and a taxon in no $Y_j$ can be moved
to another edge of the tree, which gives a second binary tree with the same induced subtrees. For
two or three taxa they differ: any two binary phylogenetic $X$-trees are then equal, so here every
pattern, even one with no loci, is decisive for every tree, while the source asks the loci to cover
$X$. None of this is proved here, as the module compares binary trees only.

The triple condition and Theorem 1 need at least four taxa, which the source does not assume. On
three taxa any two binary phylogenetic $X$-trees are equal, so the pattern with no loci is decisive
for all trees, while it covers no triple and $\binom{3}{3} = 1 > 0$.

The necessity of the four-block condition is shown with two trees that have the same splits inside
the blocks $A$, $B$, $C$, $D$ and the central splits $A \cup B$, $C \cup D$ and $A \cup C$,
$B \cup D$, a nearest-neighbour interchange: if no locus meets all four blocks, the two trees have
the same induced subtree on every locus, although they differ. The triple condition follows with
the blocks $\{x\}$, $\{y\}$, $\{z\}$ and the other taxa. The sufficient condition rests on
`iso_of_displaysQuartet_iff`: a binary tree is determined by its quartets containing one taxon.

Not stated here: that the four-block condition, for every partition of $X$ into four blocks, is
also sufficient for decisiveness for all trees (Steel and Sanderson 2010); and the results on a
single tree, Inequalities (1)–(3) of the source, among them $\sum_j (n_j - 3) \ge n - 3$ for a
pattern decisive for a tree, and that every binary phylogenetic $X$-tree has a pattern of $n - 3$
sets of four taxa decisive for it.

## References

- M. J. Sanderson, M. M. McMahon and M. Steel, "Phylogenomics with incomplete taxon coverage: the
  limits to inference", BMC Evolutionary Biology 10 (2010), 155,
  https://doi.org/10.1186/1471-2148-10-155, read in its copy on PubMed Central (PMC2897806):
  Methods, "Definitions" and "Context 1: Taxon coverage is fixed a priori" (Theorem 1 and
  Inequalities (1)–(3)), and Appendix: Proofs (proof of Theorem 1).
- M. Steel and M. J. Sanderson, "Characterizing phylogenetically decisive taxon coverage", Applied
  Mathematics Letters 23(1) (2010), 82–86, https://doi.org/10.1016/j.aml.2009.08.009 (not read).
- P. J. Humphries, *Combinatorial aspects of leaf-labelled trees*, PhD thesis, University of
  Canterbury (2008) (not read).
-/

namespace Domains.Biology.Phylogenetics.TaxonCoverageDecisiveness

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open Finset

public section

/-! ### Binary hierarchies -/

section Hierarchy

variable {α : Type*} [DecidableEq α]

-- A member of a hierarchy strictly inside `B ∪ C`, for members `B` and `C`, lies inside `B` or
-- inside `C`.
private theorem subset_or_subset_of_ssubset {S : Finset α} {H : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) {B C D : Finset α} (hB : B ∈ H) (hC : C ∈ H) (hD : D ∈ H)
    (hDsub : D ⊆ B ∪ C) (hDne : D ≠ B ∪ C) : D ⊆ B ∨ D ⊆ C := by
  have hBne := (hH.2.1 B hB).1
  rcases hH.2.2.2.1 D hD B hB with h | h | h
  · exact Or.inl h
  · rcases hH.2.2.2.1 D hD C hC with h' | h' | h'
    · exact Or.inr h'
    · exact absurd (subset_antisymm hDsub (union_subset h h')) hDne
    · left
      intro x hx
      rcases mem_union.1 (hDsub hx) with hxB | hxC
      · exact hxB
      · exact absurd hxC (disjoint_left.1 h' hx)
  · right
    intro x hx
    rcases mem_union.1 (hDsub hx) with hxB | hxC
    · exact absurd hxB (disjoint_left.1 h hx)
    · exact hxC

-- A nearest-neighbour interchange: in a binary hierarchy with members `P`, `Q`, `R`, `P ∪ Q` and
-- `P ∪ Q ∪ R`, the members `P`, `Q`, `R` pairwise disjoint, replacing `P ∪ Q` by `P ∪ R` gives a
-- binary hierarchy.
private theorem isBinaryHierarchy_swap {S : Finset α} {H : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) {P Q R : Finset α} (hP : P ∈ H) (hQ : Q ∈ H) (hR : R ∈ H)
    (hPQ : P ∪ Q ∈ H) (hU : P ∪ Q ∪ R ∈ H) (dPQ : Disjoint P Q) (dPQR : Disjoint (P ∪ Q) R) :
    IsBinaryHierarchy S (insert (P ∪ R) (H.erase (P ∪ Q))) := by
  obtain ⟨hS, hsub, hsing, hnest, hbin⟩ := hH
  have hPne := (hsub P hP).1
  have hQne := (hsub Q hQ).1
  have hRne := (hsub R hR).1
  have dPR : Disjoint P R := disjoint_of_subset_left subset_union_left dPQR
  have dQR : Disjoint Q R := disjoint_of_subset_left subset_union_right dPQR
  have hPRne : P ∪ R ≠ P ∪ Q := by
    intro h
    obtain ⟨r, hr⟩ := hRne
    have : r ∈ P ∪ Q := h ▸ mem_union_right P hr
    exact disjoint_left.1 dPQR this hr
  -- Members other than `P ∪ Q` itself.
  have hne_of_mem : ∀ C ∈ H, C ≠ P ∪ Q → C ∈ insert (P ∪ R) (H.erase (P ∪ Q)) := fun C hC h =>
    mem_insert_of_mem (mem_erase.2 ⟨h, hC⟩)
  have hP' : P ≠ P ∪ Q := by
    intro h
    obtain ⟨q, hq⟩ := hQne
    have : q ∈ P := h ▸ mem_union_right P hq
    exact disjoint_left.1 dPQ this hq
  have hR' : R ≠ P ∪ Q := by
    intro h
    obtain ⟨r, hr⟩ := hRne
    have : r ∈ P ∪ Q := h ▸ hr
    exact disjoint_left.1 dPQR this hr
  have hQ' : Q ≠ P ∪ Q := by
    intro h
    obtain ⟨p, hp⟩ := hPne
    have : p ∈ Q := h ▸ mem_union_left Q hp
    exact disjoint_left.1 dPQ hp this
  have hU' : P ∪ Q ∪ R ≠ P ∪ Q := by
    intro h
    obtain ⟨r, hr⟩ := hRne
    have : r ∈ P ∪ Q := h ▸ mem_union_right _ hr
    exact disjoint_left.1 dPQR this hr
  -- A member of `H` other than `P ∪ Q` is nested with or disjoint from `P ∪ R`.
  have hnestPR : ∀ D ∈ H, D ≠ P ∪ Q → P ∪ R ⊆ D ∨ D ⊆ P ∪ R ∨ Disjoint (P ∪ R) D := by
    intro D hD hDPQ
    have hPRU : P ∪ R ⊆ P ∪ Q ∪ R :=
      union_subset (subset_union_left.trans subset_union_left) subset_union_right
    rcases hnest D hD (P ∪ Q ∪ R) hU with h | h | h
    · by_cases hDU : D = P ∪ Q ∪ R
      · exact Or.inl (hDU ▸ hPRU)
      rcases subset_or_subset_of_ssubset ⟨hS, hsub, hsing, hnest, hbin⟩ hPQ hR hD h hDU
        with h1 | h1
      · rcases subset_or_subset_of_ssubset ⟨hS, hsub, hsing, hnest, hbin⟩ hP hQ hD h1 hDPQ
          with h2 | h2
        · exact Or.inr (Or.inl (h2.trans subset_union_left))
        · exact Or.inr (Or.inr (disjoint_of_subset_right h2
            (disjoint_union_left.2 ⟨dPQ, dQR.symm⟩)))
      · exact Or.inr (Or.inl (h1.trans subset_union_right))
    · exact Or.inl (hPRU.trans h)
    · exact Or.inr (Or.inr (disjoint_of_subset_left hPRU h.symm))
  refine ⟨mem_insert_of_mem (mem_erase.2 ⟨?_, hS⟩), ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨r, hr⟩ := hRne
    have hrS : r ∈ S := (hsub R hR).2 hr
    rw [h] at hrS
    exact disjoint_left.1 dPQR hrS hr
  · intro C hC
    rcases mem_insert.1 hC with rfl | hC
    · exact ⟨hPne.mono subset_union_left, union_subset (hsub P hP).2 (hsub R hR).2⟩
    · exact hsub C (mem_of_mem_erase hC)
  · intro x hx
    refine hne_of_mem _ (hsing x hx) fun h => ?_
    obtain ⟨p, hp⟩ := hPne
    obtain ⟨q, hq⟩ := hQne
    have hp' : p ∈ ({x} : Finset α) := h ▸ mem_union_left Q hp
    have hq' : q ∈ ({x} : Finset α) := h ▸ mem_union_right P hq
    rw [mem_singleton] at hp' hq'
    exact disjoint_left.1 dPQ hp (hp' ▸ hq'.symm ▸ hq)
  · intro C hC D hD
    rcases mem_insert.1 hC with rfl | hC <;> rcases mem_insert.1 hD with rfl | hD
    · exact Or.inl subset_rfl
    · exact hnestPR D (mem_of_mem_erase hD) (ne_of_mem_erase hD)
    · rcases hnestPR C (mem_of_mem_erase hC) (ne_of_mem_erase hC) with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h.symm)
    · exact hnest C (mem_of_mem_erase hC) D (mem_of_mem_erase hD)
  · intro C hC hcard
    rcases mem_insert.1 hC with rfl | hC
    · exact ⟨P, hne_of_mem P hP hP', R, hne_of_mem R hR hR', dPR, rfl⟩
    have hCH := mem_of_mem_erase hC
    by_cases hCU : C = P ∪ Q ∪ R
    · refine ⟨P ∪ R, mem_insert_self _ _, Q, hne_of_mem Q hQ hQ',
        disjoint_union_left.2 ⟨dPQ, dQR.symm⟩, ?_⟩
      rw [hCU]
      ext x
      simp only [mem_union]
      tauto
    obtain ⟨D₁, hD₁, D₂, hD₂, hd, hDC⟩ := hbin C hCH hcard
    -- Neither part is `P ∪ Q`: otherwise `C` would be `P ∪ Q ∪ R`.
    have key : ∀ {E F : Finset α}, E ∈ H → F ∈ H → Disjoint E F → E ∪ F = C → E ≠ P ∪ Q := by
      intro E F hE hF hEF hEFC hE'
      subst hE'
      have hFne := (hsub F hF).1
      rcases hnest C hCH (P ∪ Q ∪ R) hU with h | h | h
      · rcases subset_or_subset_of_ssubset ⟨hS, hsub, hsing, hnest, hbin⟩ hPQ hR hCH h hCU
          with h1 | h1
        · obtain ⟨y, hy⟩ := hFne
          have : y ∈ P ∪ Q := h1 (hEFC ▸ mem_union_right _ hy)
          exact disjoint_left.1 hEF this hy
        · obtain ⟨p, hp⟩ := hPne
          have : p ∈ R := h1 (hEFC ▸ mem_union_left _ (mem_union_left Q hp))
          exact disjoint_left.1 dPR hp this
      · have hRF : R ⊆ F := by
          intro r hr
          have : r ∈ C := h (mem_union_right _ hr)
          rw [← hEFC] at this
          rcases mem_union.1 this with h' | h'
          · exact absurd hr (disjoint_left.1 dPQR h')
          · exact h'
        rcases hnest F hF (P ∪ Q ∪ R) hU with h2 | h2 | h2
        · have hFR : F ⊆ R := by
            intro y hy
            rcases mem_union.1 (h2 hy) with h' | h'
            · exact absurd hy (disjoint_left.1 hEF h')
            · exact h'
          apply hCU
          rw [← hEFC, subset_antisymm hFR hRF]
        · obtain ⟨p, hp⟩ := hPne
          exact disjoint_left.1 hEF (mem_union_left Q hp)
            (h2 (mem_union_left _ (mem_union_left Q hp)))
        · obtain ⟨r, hr⟩ := hRne
          exact disjoint_left.1 h2 (hRF hr) (mem_union_right _ hr)
      · obtain ⟨p, hp⟩ := hPne
        exact disjoint_left.1 h (hEFC ▸ mem_union_left _ (mem_union_left Q hp))
          (mem_union_left _ (mem_union_left Q hp))
    exact ⟨D₁, hne_of_mem D₁ hD₁ (key hD₁ hD₂ hd hDC), D₂,
      hne_of_mem D₂ hD₂ (key hD₂ hD₁ hd.symm (by rw [union_comm]; exact hDC)), hd, hDC⟩

-- The nonempty restrictions to a nonempty subset `Y` of `S` of the members of a binary hierarchy
-- on `S` form a binary hierarchy on `Y`.
private theorem isBinaryHierarchy_restrict {S Y : Finset α} {H : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) (hYS : Y ⊆ S) (hY : Y.Nonempty) :
    IsBinaryHierarchy Y ((H.image (· ∩ Y)).filter (·.Nonempty)) := by
  obtain ⟨hS, hsub, hsing, hnest, hbin⟩ := hH
  have hmem : ∀ {C}, C ∈ (H.image (· ∩ Y)).filter (·.Nonempty) ↔
      C.Nonempty ∧ ∃ D ∈ H, D ∩ Y = C := by
    intro C
    rw [mem_filter, mem_image]
    tauto
  refine ⟨hmem.2 ⟨hY, S, hS, inter_eq_right.2 hYS⟩, fun C hC => ?_, fun x hx => ?_,
    fun C hC D hD => ?_, fun C hC hcard => ?_⟩
  · obtain ⟨hne, D, -, rfl⟩ := hmem.1 hC
    exact ⟨hne, inter_subset_right⟩
  · refine hmem.2 ⟨singleton_nonempty x, {x}, hsing x (hYS hx), ?_⟩
    ext y
    simp only [mem_inter, mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl
      exact ⟨rfl, hx⟩
  · obtain ⟨-, C₀, hC₀, rfl⟩ := hmem.1 hC
    obtain ⟨-, D₀, hD₀, rfl⟩ := hmem.1 hD
    rcases hnest C₀ hC₀ D₀ hD₀ with h | h | h
    · exact Or.inl (inter_subset_inter_right h)
    · exact Or.inr (Or.inl (inter_subset_inter_right h))
    · exact Or.inr (Or.inr (disjoint_of_subset_left inter_subset_left
        (disjoint_of_subset_right inter_subset_left h)))
  · obtain ⟨hCne, -⟩ := hmem.1 hC
    -- A member of `H` of least size whose restriction is `C`.
    have hex : (H.filter fun D => D ∩ Y = C).Nonempty := by
      obtain ⟨-, D, hD, hDC⟩ := hmem.1 hC
      exact ⟨D, mem_filter.2 ⟨hD, hDC⟩⟩
    obtain ⟨C₀, hC₀, hmin⟩ := exists_min_image _ card hex
    rw [mem_filter] at hC₀
    obtain ⟨hC₀H, hC₀C⟩ := hC₀
    have hcard₀ : 1 < C₀.card := hcard.trans_le (hC₀C ▸ card_le_card inter_subset_left)
    obtain ⟨D₁, hD₁, D₂, hD₂, hd, hDC⟩ := hbin C₀ hC₀H hcard₀
    have hD₁ne := (hsub D₁ hD₁).1
    have hD₂ne := (hsub D₂ hD₂).1
    have hcardD : C₀.card = D₁.card + D₂.card := by rw [← hDC, card_union_of_disjoint hd]
    have hrestr : D₁ ∩ Y ∪ D₂ ∩ Y = C := by rw [← union_inter_distrib_right, hDC, hC₀C]
    -- Both restrictions are nonempty, by the minimality of `C₀`.
    have hne₁ : (D₁ ∩ Y).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      have := hmin D₂ (mem_filter.2 ⟨hD₂, by rw [← hrestr, h, empty_union]⟩)
      have := hD₁ne.card_pos
      omega
    have hne₂ : (D₂ ∩ Y).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      have := hmin D₁ (mem_filter.2 ⟨hD₁, by rw [← hrestr, h, union_empty]⟩)
      have := hD₂ne.card_pos
      omega
    exact ⟨_, hmem.2 ⟨hne₁, D₁, hD₁, rfl⟩, _, hmem.2 ⟨hne₂, D₂, hD₂, rfl⟩,
      disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left hd),
      hrestr⟩

-- A binary hierarchy pulls back along an embedding.
private theorem isBinaryHierarchy_of_map {β : Type*} [DecidableEq β] (e : β ↪ α) {S : Finset β}
    {H : Finset (Finset β)} (h : IsBinaryHierarchy (S.map e) (H.image (·.map e))) :
    IsBinaryHierarchy S H := by
  obtain ⟨hS, hsub, hsing, hnest, hbin⟩ := h
  have hmem : ∀ C, C ∈ H ↔ C.map e ∈ H.image (·.map e) := fun C =>
    ⟨fun hC => mem_image_of_mem _ hC, fun hC => by
      obtain ⟨D, hD, hDC⟩ := mem_image.1 hC
      rwa [map_injective e hDC] at hD⟩
  refine ⟨(hmem S).2 hS, fun C hC => ?_, fun x hx => ?_, fun C hC D hD => ?_,
    fun C hC hcard => ?_⟩
  · obtain ⟨hne, hCS⟩ := hsub _ ((hmem C).1 hC)
    exact ⟨map_nonempty.1 hne, map_subset_map.1 hCS⟩
  · have := hsing (e x) (mem_map_of_mem e hx)
    rw [← map_singleton] at this
    exact (hmem _).2 this
  · rcases hnest _ ((hmem C).1 hC) _ ((hmem D).1 hD) with h | h | h
    · exact Or.inl (map_subset_map.1 h)
    · exact Or.inr (Or.inl (map_subset_map.1 h))
    · exact Or.inr (Or.inr ((disjoint_map e).1 h))
  · obtain ⟨D₁, hD₁, D₂, hD₂, hd, hDC⟩ := hbin _ ((hmem C).1 hC) (by rwa [card_map])
    obtain ⟨E₁, hE₁, rfl⟩ := mem_image.1 hD₁
    obtain ⟨E₂, hE₂, rfl⟩ := mem_image.1 hD₂
    refine ⟨E₁, hE₁, E₂, hE₂, (disjoint_map e).1 hd, map_injective e ?_⟩
    rw [map_union, hDC]

end Hierarchy

/-! ### Induced subtrees -/

section Induced

variable {X : Type} [Fintype X] [DecidableEq X]

-- The splits of `T` restricted to `Y`, each side of a split of `T` intersected with `Y`, keeping
-- the sides that are neither empty nor all of `Y`.
private noncomputable def restrictedSplits (T : UnrootedBinaryTree X) (Y : Finset X) :
    Finset (Finset X) :=
  ((edgeSplits T).image (· ∩ Y)).filter fun A => A.Nonempty ∧ A ≠ Y

-- The clusters of a tree seen from the leaf of `b` are its splits not containing `b`.
private theorem clusterSet_eq_filter {Z : Type} [Fintype Z] [DecidableEq Z]
    (U : UnrootedBinaryTree Z) (b : Z) : clusterSet U b = (edgeSplits U).filter (b ∉ ·) := by
  rw [← splitSet_eq_edgeSplits U b, splitSet, filter_union]
  ext C
  simp only [mem_union, mem_filter, mem_image]
  constructor
  · intro hC
    exact Or.inl ⟨hC, notMem_of_mem_clusterSet U b hC⟩
  · rintro (⟨hC, -⟩ | ⟨⟨D, hD, rfl⟩, hb⟩)
    · exact hC
    · exact absurd (mem_compl.2 (notMem_of_mem_clusterSet U b hD)) hb

/-- For two unrooted binary trees on the same nonempty finite set of decidably distinguishable
taxa, containment of all edge split sides implies a leaf-label-preserving tree isomorphism.

Sources: Semple and Steel, *Phylogenetics* (2003), Theorem 3.1.4; the binary case of the
containment criterion follows by counting the rooted clusters. -/
theorem iso_of_edgeSplits_subset {Z : Type} [Fintype Z] [DecidableEq Z] (a : Z)
    {U U' : UnrootedBinaryTree Z} (h : edgeSplits U ⊆ edgeSplits U') : U.Iso U' := by
  apply iso_of_clusterSet_eq a
  have hs : clusterSet U a ⊆ clusterSet U' a := by
    rw [clusterSet_eq_filter, clusterSet_eq_filter]
    exact filter_subset_filter _ h
  apply eq_of_subset_of_card_le hs
  have h₁ := IsBinaryHierarchy.card_add_one (isBinaryHierarchy_clusterSet U a)
  have h₂ := IsBinaryHierarchy.card_add_one (isBinaryHierarchy_clusterSet U' a)
  omega

-- Two trees with the same splits are isomorphic.
private theorem iso_of_edgeSplits_eq {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {U U' : UnrootedBinaryTree Z} (h : edgeSplits U = edgeSplits U') : U.Iso U' := by
  obtain ⟨b⟩ := ‹Nonempty Z›
  exact iso_of_clusterSet_eq b (by rw [clusterSet_eq_filter, clusterSet_eq_filter, h])

-- Isomorphic trees have the same splits.
private theorem edgeSplits_eq_of_iso {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {U U' : UnrootedBinaryTree Z} (h : U.Iso U') : edgeSplits U = edgeSplits U' := by
  obtain ⟨b⟩ := ‹Nonempty Z›
  rw [← splitSet_eq_edgeSplits U b, ← splitSet_eq_edgeSplits U' b, splitSet, splitSet,
    clusterSet_eq_of_iso h b]

-- The restrictions to `Y.erase a` of the clusters of `T` seen from the leaf of `a`, as subsets
-- of the taxa of `Y`.
private noncomputable def inducedClusters (T : UnrootedBinaryTree X) (Y : Finset X) (a : X) :
    Finset (Finset Y) :=
  (((clusterSet T a).image (· ∩ Y.erase a)).filter (·.Nonempty)).image (·.subtype (· ∈ Y))

private theorem map_inducedClusters (T : UnrootedBinaryTree X) (Y : Finset X) (a : X) :
    (inducedClusters T Y a).image (·.map (Function.Embedding.subtype (· ∈ Y))) =
      ((clusterSet T a).image (· ∩ Y.erase a)).filter (·.Nonempty) := by
  rw [inducedClusters, image_image]
  refine (image_congr fun C hC => ?_).trans image_id
  obtain ⟨hC, -⟩ := mem_filter.1 hC
  obtain ⟨D, -, rfl⟩ := mem_image.1 hC
  exact subtype_map_of_mem fun x hx => mem_of_mem_erase (mem_inter.1 hx).2

private theorem isBinaryHierarchy_inducedClusters (T : UnrootedBinaryTree X) {Y : Finset X}
    {a : X} (ha : a ∈ Y) (hY : 2 ≤ Y.card) :
    IsBinaryHierarchy (univ.erase (⟨a, ha⟩ : Y)) (inducedClusters T Y a) := by
  apply isBinaryHierarchy_of_map (Function.Embedding.subtype (· ∈ Y))
  have hmap :
      (univ.erase (⟨a, ha⟩ : Y)).map (Function.Embedding.subtype (· ∈ Y)) = Y.erase a := by
    ext x
    simp only [mem_map, mem_erase, mem_univ, and_true, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨fun h => hy (Subtype.ext h), y.2⟩
    · rintro ⟨hxa, hxY⟩
      exact ⟨⟨x, hxY⟩, fun h => hxa (congrArg Subtype.val h), rfl⟩
  rw [hmap, map_inducedClusters]
  refine isBinaryHierarchy_restrict (isBinaryHierarchy_clusterSet T a) ?_ ?_
  · exact fun x hx => mem_erase.2 ⟨ne_of_mem_erase hx, mem_univ x⟩
  · rw [← card_pos, card_erase_of_mem ha]
    omega

private theorem exists_inducedClusters (T : UnrootedBinaryTree X) {Y : Finset X}
    (hY : 2 ≤ Y.card) : ∃ a, ∃ ha : a ∈ Y,
      ∃ U : UnrootedBinaryTree Y, clusterSet U ⟨a, ha⟩ = inducedClusters T Y a := by
  obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < Y.card)
  exact ⟨a, ha, exists_clusterSet_eq _ _ (isBinaryHierarchy_inducedClusters T ha hY)⟩

-- The induced subtree `T|Y` of `T` on a set `Y` of at least two taxa: the tree on the taxa of `Y`
-- whose clusters seen from the leaf of a chosen taxon `a ∈ Y` are the nonempty restrictions to
-- `Y` of the clusters of `T` seen from the leaf of `a`. Its splits are the restrictions to `Y` of
-- the splits of `T` (`map_edgeSplits_induced`).
noncomputable def induced (T : UnrootedBinaryTree X) (Y : Finset X) (hY : 2 ≤ Y.card) :
    UnrootedBinaryTree Y :=
  (exists_inducedClusters T hY).choose_spec.choose_spec.choose

omit [Fintype X] in
private theorem complMap (Y : Finset X) (D : Finset Y) :
    Dᶜ.map (Function.Embedding.subtype (· ∈ Y)) =
      Y \ D.map (Function.Embedding.subtype (· ∈ Y)) := by
  ext x
  simp only [mem_map, mem_compl, mem_sdiff, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, fun ⟨z, hz, hzy⟩ => hy (Subtype.ext hzy ▸ hz)⟩
  · rintro ⟨hx, hxD⟩
    exact ⟨⟨x, hx⟩, fun h => hxD ⟨_, h, rfl⟩, rfl⟩

-- The splits of the induced subtree, as sets of taxa, are the restricted splits.
private theorem map_edgeSplits_induced (T : UnrootedBinaryTree X) (Y : Finset X)
    (hY : 2 ≤ Y.card) :
    (edgeSplits (induced T Y hY)).image (·.map (Function.Embedding.subtype (· ∈ Y))) =
      restrictedSplits T Y := by
  have hU := (exists_inducedClusters T hY).choose_spec.choose_spec.choose_spec
  have ha := (exists_inducedClusters T hY).choose_spec.choose
  set a := (exists_inducedClusters T hY).choose
  change clusterSet (induced T Y hY) ⟨a, ha⟩ = inducedClusters T Y a at hU
  rw [← splitSet_eq_edgeSplits _ ⟨a, ha⟩, splitSet, hU, image_union, map_inducedClusters]
  have hcompl : (inducedClusters T Y a).image (fun D => Dᶜ.map
      (Function.Embedding.subtype (· ∈ Y))) =
      (((clusterSet T a).image (· ∩ Y.erase a)).filter (·.Nonempty)).image (Y \ ·) := by
    rw [← map_inducedClusters, image_image]
    exact image_congr fun D _ => complMap Y D
  rw [show ((inducedClusters T Y a).image (·ᶜ)).image
      (·.map (Function.Embedding.subtype (· ∈ Y))) =
      (inducedClusters T Y a).image (fun D => Dᶜ.map (Function.Embedding.subtype (· ∈ Y))) by
    rw [image_image]; rfl, hcompl, restrictedSplits, ← splitSet_eq_edgeSplits T a, splitSet]
  have haC : ∀ C ∈ clusterSet T a, a ∉ C := fun C hC => notMem_of_mem_clusterSet T a hC
  have herase : (clusterSet T a).image (· ∩ Y.erase a) = (clusterSet T a).image (· ∩ Y) := by
    refine image_congr fun C hC => ?_
    ext x
    simp only [mem_inter, mem_erase]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, fun hxa => haC C hC (hxa ▸ h.1), h.2⟩
  rw [herase]
  -- For a cluster `C`, the restriction of `Cᶜ` is `Y \ (C ∩ Y)`, which holds `a`.
  have hcomp : ∀ C : Finset X, Cᶜ ∩ Y = Y \ (C ∩ Y) := by
    intro C
    ext x
    simp only [mem_inter, mem_compl, mem_sdiff]
    tauto
  have haY : ∀ C ∈ clusterSet T a, C ∩ Y ≠ Y := fun C hC h =>
    haC C hC (mem_inter.1 (h.symm ▸ ha : a ∈ C ∩ Y)).1
  have hsdiff_ne : ∀ C : Finset X, (Y \ (C ∩ Y)) = Y → C ∩ Y = ∅ := by
    intro C h
    ext x
    simp only [mem_inter, notMem_empty, iff_false, not_and]
    intro hxC hxY
    have : x ∈ Y \ (C ∩ Y) := h.symm ▸ hxY
    exact (mem_sdiff.1 this).2 (mem_inter.2 ⟨hxC, hxY⟩)
  ext A
  simp only [mem_union, mem_image, mem_filter]
  constructor
  · rintro (⟨⟨C, hC, rfl⟩, hne⟩ | ⟨B, ⟨⟨C, hC, rfl⟩, hne⟩, rfl⟩)
    · exact ⟨⟨C, Or.inl hC, rfl⟩, hne, haY C hC⟩
    · refine ⟨⟨Cᶜ, Or.inr ⟨C, hC, rfl⟩, hcomp C⟩, ⟨a, ?_⟩, fun h => ?_⟩
      · exact mem_sdiff.2 ⟨ha, fun h => haC C hC (mem_inter.1 h).1⟩
      · rw [hsdiff_ne C h] at hne
        exact not_nonempty_empty hne
  · rintro ⟨⟨B, hB | ⟨C, hC, rfl⟩, rfl⟩, hne, hY'⟩
    · exact Or.inl ⟨⟨B, hB, rfl⟩, hne⟩
    · right
      refine ⟨C ∩ Y, ⟨⟨C, hC, rfl⟩, ?_⟩, (hcomp C).symm⟩
      rw [nonempty_iff_ne_empty]
      intro h
      apply hY'
      rw [hcomp C, h, sdiff_empty]

/-- If `T` is an unrooted binary tree on a finite set `X` of decidably distinguishable taxa,
`Y` contains at least two taxa, and `A` is a side of an edge split of `T` meeting `Y` on both
sides, the restriction of `A` to the subtype `Y` is a side of an edge of the induced tree.

Sources: Chernomor, von Haeseler and Minh (2016), Background, equation (2),
https://doi.org/10.1093/sysbio/syw037. -/
theorem subtype_mem_edgeSplits_induced (T : UnrootedBinaryTree X) (Y : Finset X)
    (hY : 2 ≤ Y.card) {A : Finset X} (hA : A ∈ edgeSplits T)
    (hmeet : (A ∩ Y).Nonempty) (hproper : A ∩ Y ≠ Y) :
    A.subtype (· ∈ Y) ∈ edgeSplits (induced T Y hY) := by
  classical
  let e := Function.Embedding.subtype (· ∈ Y)
  have he : (A.subtype (· ∈ Y)).map e = A ∩ Y := by ext x; simp [e]
  have hm : A ∩ Y ∈ restrictedSplits T Y :=
    mem_filter.mpr ⟨mem_image_of_mem _ hA, hmeet, hproper⟩
  rw [← map_edgeSplits_induced T Y hY] at hm
  obtain ⟨B, hB, eq⟩ := mem_image.mp hm
  exact map_injective e (eq.trans he.symm) ▸ hB

-- Agreement of induced subtrees is equality of restricted splits.
private theorem iso_induced_iff (T T' : UnrootedBinaryTree X) (Y : Finset X) (hY : 2 ≤ Y.card) :
    (induced T Y hY).Iso (induced T' Y hY) ↔ restrictedSplits T Y = restrictedSplits T' Y := by
  have : Nonempty Y := by
    obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < Y.card)
    exact ⟨⟨a, ha⟩⟩
  rw [← map_edgeSplits_induced T Y hY, ← map_edgeSplits_induced T' Y hY]
  constructor
  · intro h
    rw [edgeSplits_eq_of_iso h]
  · intro h
    exact iso_of_edgeSplits_eq (image_injective (map_injective _) h)

-- On a set of fewer than two taxa there are no restricted splits.
private theorem restrictedSplits_eq_empty (T : UnrootedBinaryTree X) {Y : Finset X}
    (hY : Y.card < 2) : restrictedSplits T Y = ∅ := by
  rw [restrictedSplits, filter_eq_empty_iff]
  rintro A hA ⟨hne, hAY⟩
  obtain ⟨B, -, rfl⟩ := mem_image.1 hA
  apply hAY
  obtain ⟨x, hx⟩ := hne
  have hxY := (mem_inter.1 hx).2
  have hY1 : Y = {x} := by
    rw [eq_singleton_iff_unique_mem]
    refine ⟨hxY, fun y hy => ?_⟩
    by_contra hyx
    have : ({x, y} : Finset X) ⊆ Y := by
      intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact hxY
      · rw [mem_singleton] at hz
        exact hz ▸ hy
    have := card_le_card this
    rw [card_pair_eq_two_iff.2 (fun h => hyx h.symm)] at this
    omega
  rw [hY1] at hx ⊢
  exact subset_antisymm inter_subset_right (singleton_subset_iff.2 hx)

-- `T` and `T'` agree on `Y` exactly when they have the same restricted splits on `Y`.
private theorem agree_iff (T T' : UnrootedBinaryTree X) (Y : Finset X) :
    (∀ h : 2 ≤ Y.card, (induced T Y h).Iso (induced T' Y h)) ↔
      restrictedSplits T Y = restrictedSplits T' Y := by
  by_cases hY : 2 ≤ Y.card
  · exact ⟨fun h => (iso_induced_iff T T' Y hY).1 (h hY), fun h hY' =>
      (iso_induced_iff T T' Y hY').2 h⟩
  · rw [restrictedSplits_eq_empty T (by omega), restrictedSplits_eq_empty T' (by omega)]
    exact ⟨fun _ => rfl, fun _ h => absurd h hY⟩

end Induced

end

/-! ### Decisiveness -/

@[expose] public section

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **Phylogenetic decisiveness of taxon coverage for a binary tree.** Let $X$ be a finite set of
taxa. A binary phylogenetic $X$-tree is a finite tree whose leaves, the vertices of degree $1$, are
labelled bijectively by $X$, and whose other vertices have degree $3$; two such trees are equal when
a graph isomorphism maps each leaf to the leaf with the same label. Removing an edge of a tree
splits its taxa into two sides, a split of the tree. For a set $Y \subseteq X$ of at least two taxa,
the induced subtree $T|_Y$ is the binary phylogenetic $Y$-tree whose splits are the pairs
$A \cap Y$, $Y \setminus A$ for the splits $A$, $X \setminus A$ of $T$ with both $A \cap Y$ and
$Y \setminus A$ nonempty; for a set $Y$ of fewer than two taxa, $T|_Y = T'|_Y$ holds for all trees
$T$ and $T'$. A pattern of taxon coverage is a family $Y_1, \dots, Y_k$ of subsets of $X$, $Y_j$ the
taxa with data for the locus $j$. It is decisive for a binary phylogenetic $X$-tree $T$ if every
binary phylogenetic $X$-tree $T'$ with $T'|_{Y_j} = T|_{Y_j}$ for every $j$ equals $T$.

Source: introduced here, for the decisiveness of a pattern of taxon coverage for a tree of
Sanderson, McMahon and Steel (2010), Methods, "Definitions", which is defined there as the induced
subtrees $T|_{Y_1}, \dots, T|_{Y_k}$ defining $T$: $X$ is the union of $Y_1, \dots, Y_k$, and $T$ is
the only phylogenetic $X$-tree, binary or not, that displays them. -/
def IsDecisiveFor {k : ℕ} (Y : Fin k → Finset X) (T : UnrootedBinaryTree X) : Prop :=
  ∀ T' : UnrootedBinaryTree X,
    (∀ j, ∀ h : 2 ≤ (Y j).card, (induced T' (Y j) h).Iso (induced T (Y j) h)) → T'.Iso T

/-- **Phylogenetic decisiveness of taxon coverage for all trees.** Let $X$ be a finite set of taxa.
A binary phylogenetic $X$-tree is a finite tree whose leaves, the vertices of degree $1$, are
labelled bijectively by $X$, and whose other vertices have degree $3$; two such trees are equal when
a graph isomorphism maps each leaf to the leaf with the same label. Removing an edge of a tree
splits its taxa into two sides, a split of the tree. For a set $Y \subseteq X$ of at least two taxa,
the induced subtree $T|_Y$ is the binary phylogenetic $Y$-tree whose splits are the pairs
$A \cap Y$, $Y \setminus A$ for the splits $A$, $X \setminus A$ of $T$ with both $A \cap Y$ and
$Y \setminus A$ nonempty; for a set $Y$ of fewer than two taxa, $T|_Y = T'|_Y$ holds for all trees
$T$ and $T'$. A pattern of taxon coverage is a family $Y_1, \dots, Y_k$ of subsets of $X$, $Y_j$ the
taxa with data for the locus $j$. It is decisive for all trees if any two binary phylogenetic
$X$-trees $T$ and $T'$ with $T|_{Y_j} = T'|_{Y_j}$ for every $j$ are equal.

Source: introduced here, for phylogenetic decisiveness for all trees of Sanderson, McMahon and Steel
(2010), Methods, "Definitions", which is defined there in these words, with $T|_Y$ the tree obtained
from the minimal subtree of $T$ connecting $Y$ by suppressing its vertices of degree two. -/
def IsDecisive {k : ℕ} (Y : Fin k → Finset X) : Prop :=
  ∀ T T' : UnrootedBinaryTree X,
    (∀ j, ∀ h : 2 ≤ (Y j).card, (induced T (Y j) h).Iso (induced T' (Y j) h)) → T.Iso T'

-- Decisiveness for all trees is decisiveness for every tree.
theorem isDecisive_iff_forall_isDecisiveFor {k : ℕ} (Y : Fin k → Finset X) :
    IsDecisive Y ↔ ∀ T, IsDecisiveFor Y T :=
  ⟨fun h T T' hT' => h T' T hT', fun h T T' hTT' => h T' T hTT'⟩

/-- **Decisive taxon coverage meets every partition of the taxa into four blocks.** Let $X$ be a
finite set of taxa and $Y_1, \dots, Y_k$ a pattern of taxon coverage, a family of subsets of $X$,
$Y_j$ the taxa with data for the locus $j$. Call it decisive for all trees if any two binary
phylogenetic $X$-trees $T$ and $T'$ with $T|_{Y_j} = T'|_{Y_j}$ for every $j$ are equal. Here a
binary phylogenetic $X$-tree is a finite tree whose leaves, the vertices of degree $1$, are labelled
bijectively by $X$, and whose other vertices have degree $3$, two such trees being equal when a
graph isomorphism maps each leaf to the leaf with the same label; and for $Y \subseteq X$ with at
least two taxa, $T|_Y$ is the binary phylogenetic $Y$-tree whose splits are the pairs $A \cap Y$,
$Y \setminus A$ for the splits $A$, $X \setminus A$ of $T$ (the two sides of an edge) with both
$A \cap Y$ and $Y \setminus A$ nonempty, while $T|_Y = T'|_Y$ for all $T$, $T'$ when $Y$ has fewer
than two taxa. If the pattern is decisive for all trees and $A$, $B$, $C$, $D$ are nonempty,
pairwise disjoint sets of taxa with union $X$, then some $Y_j$ meets each of $A$, $B$, $C$ and $D$.

Source: Sanderson, McMahon and Steel (2010), Methods, "Context 1: Taxon coverage is fixed a priori",
which states that this condition, for every partition of $X$ into four blocks, is necessary and
sufficient for decisiveness for all trees, citing Steel and Sanderson (2010) (not read); the proof
of necessity is derived here. -/
theorem exists_inter_nonempty_of_isDecisive {k : ℕ} {Y : Fin k → Finset X} (hY : IsDecisive Y)
    {A B C D : Finset X} (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hD : D.Nonempty) (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (hcover : A ∪ B ∪ C ∪ D = univ) :
    ∃ j, (Y j ∩ A).Nonempty ∧ (Y j ∩ B).Nonempty ∧ (Y j ∩ C).Nonempty ∧
      (Y j ∩ D).Nonempty := by
  by_contra hcon
  -- Every locus misses one of the four blocks.
  have hmiss : ∀ j, (∀ x ∈ Y j, x ∉ A) ∨ (∀ x ∈ Y j, x ∉ B) ∨ (∀ x ∈ Y j, x ∉ C) ∨
      (∀ x ∈ Y j, x ∉ D) := by
    intro j
    by_contra h
    simp only [not_or, not_forall, not_not] at h
    obtain ⟨⟨a, ha, haA⟩, ⟨b, hb, hbB⟩, ⟨c, hc, hcC⟩, ⟨d, hd, hdD⟩⟩ := h
    exact hcon ⟨j, ⟨a, mem_inter.2 ⟨ha, haA⟩⟩, ⟨b, mem_inter.2 ⟨hb, hbB⟩⟩,
      ⟨c, mem_inter.2 ⟨hc, hcC⟩⟩, ⟨d, mem_inter.2 ⟨hd, hdD⟩⟩⟩
  have hcov : ∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D := by
    intro x
    have : x ∈ A ∪ B ∪ C ∪ D := hcover ▸ mem_univ x
    simp only [mem_union] at this
    tauto
  have dAB := disjoint_left.1 hAB
  have dAC := disjoint_left.1 hAC
  have dAD := disjoint_left.1 hAD
  have dBC := disjoint_left.1 hBC
  have dBD := disjoint_left.1 hBD
  have dCD := disjoint_left.1 hCD
  obtain ⟨a, haD⟩ := hD
  -- The clusters, seen from the leaf of `a`, of a tree with the splits `A`, `B`, `C`, `D` and
  -- `A ∪ B | C ∪ D`.
  have hsub : ∀ E : Finset X, (∀ x ∈ E, x ∉ D) → E ⊆ univ.erase a := fun E hE x hx =>
    mem_erase.2 ⟨fun h => hE x hx (h ▸ haD), mem_univ x⟩
  have hAS := hsub A fun x hx => dAD hx
  have hBS := hsub B fun x hx => dBD hx
  have hCS := hsub C fun x hx => dCD hx
  have hF : ∀ E ∈ ({A, B, C, A ∪ B, A ∪ B ∪ C} : Finset (Finset X)),
      E.Nonempty ∧ E ⊆ univ.erase a := by
    intro E hE
    simp only [mem_insert, mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hA, hAS⟩
    · exact ⟨hB, hBS⟩
    · exact ⟨hC, hCS⟩
    · exact ⟨hA.mono subset_union_left, union_subset hAS hBS⟩
    · exact ⟨hA.mono (subset_union_left.trans subset_union_left),
        union_subset (union_subset hAS hBS) hCS⟩
  have hlam : ∀ E ∈ ({A, B, C, A ∪ B, A ∪ B ∪ C} : Finset (Finset X)),
      ∀ E' ∈ ({A, B, C, A ∪ B, A ∪ B ∪ C} : Finset (Finset X)),
        E ⊆ E' ∨ E' ⊆ E ∨ Disjoint E E' := by
    have hABC : Disjoint (A ∪ B) C := disjoint_union_left.2 ⟨hAC, hBC⟩
    intro E hE E' hE'
    simp only [mem_insert, mem_singleton] at hE hE'
    rcases hE with rfl | rfl | rfl | rfl | rfl <;> rcases hE' with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact Or.inl subset_rfl
      | exact Or.inl subset_union_left
      | exact Or.inl subset_union_right
      | exact Or.inl (subset_union_left.trans subset_union_left)
      | exact Or.inl (subset_union_right.trans subset_union_left)
      | exact Or.inr (Or.inl subset_union_left)
      | exact Or.inr (Or.inl subset_union_right)
      | exact Or.inr (Or.inl (subset_union_left.trans subset_union_left))
      | exact Or.inr (Or.inl (subset_union_right.trans subset_union_left))
      | exact Or.inr (Or.inr hAB)
      | exact Or.inr (Or.inr hAC)
      | exact Or.inr (Or.inr hBC)
      | exact Or.inr (Or.inr hAB.symm)
      | exact Or.inr (Or.inr hAC.symm)
      | exact Or.inr (Or.inr hBC.symm)
      | exact Or.inr (Or.inr hABC)
      | exact Or.inr (Or.inr hABC.symm)
  obtain ⟨H, hH, hFH⟩ := exists_isBinaryHierarchy_superset (hA.mono hAS) hF hlam
  have hAH : A ∈ H := hFH (by simp)
  have hBH : B ∈ H := hFH (by simp)
  have hCH : C ∈ H := hFH (by simp)
  have hABH : A ∪ B ∈ H := hFH (by simp)
  have hUH : A ∪ B ∪ C ∈ H := hFH (by simp)
  have hH' := isBinaryHierarchy_swap hH hAH hBH hCH hABH hUH hAB
    (disjoint_union_left.2 ⟨hAC, hBC⟩)
  obtain ⟨T, hT⟩ := exists_clusterSet_eq a H hH
  obtain ⟨T', hT'⟩ := exists_clusterSet_eq a _ hH'
  -- The clusters other than `A ∪ B`, which the two trees share.
  set G := H.erase (A ∪ B) with hG
  obtain ⟨a', ha'A⟩ := hA
  obtain ⟨b, hbB⟩ := hB
  obtain ⟨c, hcC⟩ := hC
  have hbA : b ∉ A := fun h => dAB h hbB
  have hcA : c ∉ A := fun h => dAC h hcC
  have hcB : c ∉ B := fun h => dBC h hcC
  have ha'B : a' ∉ B := dAB ha'A
  have hAG : A ∈ G := mem_erase.2 ⟨fun h => hbA (by rw [h]; exact mem_union_right A hbB), hAH⟩
  have hBG : B ∈ G := mem_erase.2 ⟨fun h => ha'B (by rw [h]; exact mem_union_left B ha'A), hBH⟩
  have hCG : C ∈ G := mem_erase.2 ⟨fun h => by
    have : c ∈ A ∪ B := h ▸ hcC
    rcases mem_union.1 this with h' | h'
    · exact hcA h'
    · exact hcB h', hCH⟩
  have hUG : A ∪ B ∪ C ∈ G := mem_erase.2 ⟨fun h => by
    have : c ∈ A ∪ B := h ▸ mem_union_right _ hcC
    rcases mem_union.1 this with h' | h'
    · exact hcA h'
    · exact hcB h', hUH⟩
  have hsplit : ∀ (U : UnrootedBinaryTree X) (P : Finset X), clusterSet U a = insert P G →
      edgeSplits U = insert P G ∪ (insert P G).image (·ᶜ) := by
    intro U P hU
    rw [← splitSet_eq_edgeSplits U a, splitSet, hU]
  have hsplitT := hsplit T (A ∪ B) (by rw [hT, hG, insert_erase hABH])
  have hsplitT' := hsplit T' (A ∪ C) hT'
  -- The restrictions to `Z` of the common splits.
  let W : Finset X → Finset (Finset X) := fun Z => (G ∪ G.image (·ᶜ)).image (· ∩ Z)
  have himage : ∀ P Z : Finset X, P ∩ Z ∈ W Z → Pᶜ ∩ Z ∈ W Z →
      (insert P G ∪ (insert P G).image (·ᶜ)).image (· ∩ Z) = W Z := by
    intro P Z h1 h2
    ext E
    simp only [W, mem_image, mem_union, mem_insert] at h1 h2 ⊢
    constructor
    · rintro ⟨F, (rfl | hF) | ⟨F', rfl | hF', rfl⟩, rfl⟩
      · exact h1
      · exact ⟨F, Or.inl hF, rfl⟩
      · exact h2
      · exact ⟨F'ᶜ, Or.inr ⟨F', hF', rfl⟩, rfl⟩
    · rintro ⟨F, hF | ⟨F', hF', rfl⟩, rfl⟩
      · exact ⟨F, Or.inl (Or.inr hF), rfl⟩
      · exact ⟨F'ᶜ, Or.inr ⟨F', Or.inr hF', rfl⟩, rfl⟩
  have hin : ∀ {F P Z : Finset X}, F ∈ G → F ∩ Z = P ∩ Z → P ∩ Z ∈ W Z := fun hF h =>
    mem_image.2 ⟨_, mem_union_left _ hF, h⟩
  have hin' : ∀ {F P Z : Finset X}, F ∈ G → Fᶜ ∩ Z = P ∩ Z → P ∩ Z ∈ W Z := fun hF h =>
    mem_image.2 ⟨_, mem_union_right _ (mem_image_of_mem _ hF), h⟩
  have hagree : ∀ j, ∀ h : 2 ≤ (Y j).card, (induced T (Y j) h).Iso (induced T' (Y j) h) := by
    intro j
    rw [agree_iff, restrictedSplits, restrictedSplits, hsplitT, hsplitT']
    have hmj := hmiss j
    generalize Y j = Z at hmj ⊢
    have hx : ∀ x, (x ∈ A → x ∉ B) ∧ (x ∈ A → x ∉ C) ∧ (x ∈ A → x ∉ D) ∧ (x ∈ B → x ∉ C) ∧
        (x ∈ B → x ∉ D) ∧ (x ∈ C → x ∉ D) ∧ (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) := fun x =>
      ⟨fun h => dAB h, fun h => dAC h, fun h => dAD h, fun h => dBC h, fun h => dBD h,
        fun h => dCD h, hcov x⟩
    rcases hmj with hm | hm | hm | hm
    · rw [himage (A ∪ B) Z (hin hBG ?_) (hin' hBG ?_), himage (A ∪ C) Z (hin hCG ?_) (hin' hCG ?_)]
      all_goals
        ext x
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hx x
        have h8 := hm x
        simp only [mem_inter, mem_union, mem_compl]
        clear * - h1 h2 h3 h4 h5 h6 h7 h8
        generalize (x ∈ A) = pa at *
        generalize (x ∈ B) = pb at *
        generalize (x ∈ C) = pc at *
        generalize (x ∈ D) = pd at *
        generalize (x ∈ Z) = pz at *
        by_cases pa <;> by_cases pb <;> by_cases pc <;> by_cases pd <;> by_cases pz <;>
          simp_all
    · rw [himage (A ∪ B) Z (hin hAG ?_) (hin' hAG ?_), himage (A ∪ C) Z (hin hUG ?_) (hin' hUG ?_)]
      all_goals
        ext x
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hx x
        have h8 := hm x
        simp only [mem_inter, mem_union, mem_compl]
        clear * - h1 h2 h3 h4 h5 h6 h7 h8
        generalize (x ∈ A) = pa at *
        generalize (x ∈ B) = pb at *
        generalize (x ∈ C) = pc at *
        generalize (x ∈ D) = pd at *
        generalize (x ∈ Z) = pz at *
        by_cases pa <;> by_cases pb <;> by_cases pc <;> by_cases pd <;> by_cases pz <;>
          simp_all
    · rw [himage (A ∪ B) Z (hin hUG ?_) (hin' hUG ?_), himage (A ∪ C) Z (hin hAG ?_) (hin' hAG ?_)]
      all_goals
        ext x
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hx x
        have h8 := hm x
        simp only [mem_inter, mem_union, mem_compl]
        clear * - h1 h2 h3 h4 h5 h6 h7 h8
        generalize (x ∈ A) = pa at *
        generalize (x ∈ B) = pb at *
        generalize (x ∈ C) = pc at *
        generalize (x ∈ D) = pd at *
        generalize (x ∈ Z) = pz at *
        by_cases pa <;> by_cases pb <;> by_cases pc <;> by_cases pd <;> by_cases pz <;>
          simp_all
    · rw [himage (A ∪ B) Z (hin' hCG ?_) (hin hCG ?_), himage (A ∪ C) Z (hin' hBG ?_) (hin hBG ?_)]
      all_goals
        ext x
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hx x
        have h8 := hm x
        simp only [mem_inter, mem_union, mem_compl]
        clear * - h1 h2 h3 h4 h5 h6 h7 h8
        generalize (x ∈ A) = pa at *
        generalize (x ∈ B) = pb at *
        generalize (x ∈ C) = pc at *
        generalize (x ∈ D) = pd at *
        generalize (x ∈ Z) = pz at *
        by_cases pa <;> by_cases pb <;> by_cases pc <;> by_cases pd <;> by_cases pz <;>
          simp_all
  have hcl := clusterSet_eq_of_iso (hY T T' hagree) a
  rw [hT, hT'] at hcl
  have hmem : A ∪ B ∈ insert (A ∪ C) G := hcl ▸ hABH
  rcases mem_insert.1 hmem with h | h
  · have : b ∈ A ∪ C := h ▸ mem_union_right A hbB
    rcases mem_union.1 this with h' | h'
    · exact hbA h'
    · exact dBC hbB h'
  · exact (ne_of_mem_erase h) rfl


/-- **Decisive taxon coverage covers every triple of taxa.** Let $X$ be a finite set of taxa and
$Y_1, \dots, Y_k$ a pattern of taxon coverage, a family of subsets of $X$, $Y_j$ the taxa with data
for the locus $j$. Call it decisive for all trees if any two binary phylogenetic $X$-trees $T$ and
$T'$ with $T|_{Y_j} = T'|_{Y_j}$ for every $j$ are equal. Here a binary phylogenetic $X$-tree is a
finite tree whose leaves, the vertices of degree $1$, are labelled bijectively by $X$, and whose
other vertices have degree $3$, two such trees being equal when a graph isomorphism maps each leaf
to the leaf with the same label; and for $Y \subseteq X$ with at least two taxa, $T|_Y$ is the
binary phylogenetic $Y$-tree whose splits are the pairs $A \cap Y$, $Y \setminus A$ for the splits
$A$, $X \setminus A$ of $T$ (the two sides of an edge) with both $A \cap Y$ and $Y \setminus A$
nonempty, while $T|_Y = T'|_Y$ for all $T$, $T'$ when $Y$ has fewer than two taxa. If $X$ has at
least four taxa and the pattern is decisive for all trees, then every set of three taxa is contained
in some $Y_j$.

Source: Sanderson, McMahon and Steel (2010), Methods, "Context 1: Taxon coverage is fixed a priori",
and Appendix, proof of Theorem 1, which state it for every number of taxa, citing Humphries (2008),
Lemma 6.2.1 (not read); the hypothesis that $X$ has at least four taxa corrects it, and the proof,
from the four-block condition, is derived here. -/
theorem exists_subset_of_isDecisive (hn : 4 ≤ Fintype.card X) {k : ℕ} {Y : Fin k → Finset X}
    (hY : IsDecisive Y) {t : Finset X} (ht : t.card = 3) : ∃ j, t ⊆ Y j := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 ht
  have hrest : ({x, y, z}ᶜ : Finset X).Nonempty := by
    rw [← card_pos, card_compl, ht]
    omega
  obtain ⟨j, hx, hy, hz, -⟩ := exists_inter_nonempty_of_isDecisive hY (A := {x}) (B := {y})
    (C := {z}) (D := {x, y, z}ᶜ) (singleton_nonempty x) (singleton_nonempty y)
    (singleton_nonempty z) hrest (disjoint_singleton.2 hxy) (disjoint_singleton.2 hxz)
    (by simp) (disjoint_singleton.2 hyz) (by simp) (by simp)
    (by ext w; simp only [mem_union, mem_singleton, mem_compl, mem_insert, mem_univ, iff_true]
        tauto)
  have hmem : ∀ w, (Y j ∩ {w}).Nonempty → w ∈ Y j := by
    rintro w ⟨v, hv⟩
    rw [mem_inter, mem_singleton] at hv
    exact hv.2 ▸ hv.1
  refine ⟨j, fun w hw => ?_⟩
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact hmem _ hx
  · exact hmem _ hy
  · exact hmem _ hz

-- The quartets of a tree on four taxa of `Y` are read off its restricted splits on `Y`.
private theorem displaysQuartet_iff_restrictedSplits (T : UnrootedBinaryTree X) {Y : Finset X}
    {x y z w : X} (hx : x ∈ Y) (hy : y ∈ Y) (hz : z ∈ Y) (hw : w ∈ Y) :
    DisplaysQuartet T x y z w ↔ ∃ B ∈ restrictedSplits T Y, x ∈ B ∧ y ∈ B ∧ z ∉ B ∧ w ∉ B := by
  constructor
  · rintro ⟨A, hA, hxA, hyA, hzA, hwA⟩
    refine ⟨A ∩ Y, mem_filter.2 ⟨mem_image_of_mem _ hA, ⟨x, mem_inter.2 ⟨hxA, hx⟩⟩, fun h => ?_⟩,
      mem_inter.2 ⟨hxA, hx⟩, mem_inter.2 ⟨hyA, hy⟩, fun h => hzA (mem_inter.1 h).1,
      fun h => hwA (mem_inter.1 h).1⟩
    have hz' : z ∈ A ∩ Y := by rw [h]; exact hz
    exact hzA (mem_inter.1 hz').1
  · rintro ⟨B, hB, hxB, hyB, hzB, hwB⟩
    obtain ⟨hB, -⟩ := mem_filter.1 hB
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
    exact ⟨A, hA, (mem_inter.1 hxB).1, (mem_inter.1 hyB).1, fun h => hzB (mem_inter.2 ⟨h, hz⟩),
      fun h => hwB (mem_inter.2 ⟨h, hw⟩)⟩

/-- **Covered quartets of one taxon make taxon coverage decisive.** Let $X$ be a finite set of taxa
and $Y_1, \dots, Y_k$ a pattern of taxon coverage, a family of subsets of $X$, $Y_j$ the taxa with
data for the locus $j$. Call it decisive for all trees if any two binary phylogenetic $X$-trees $T$
and $T'$ with $T|_{Y_j} = T'|_{Y_j}$ for every $j$ are equal. Here a binary phylogenetic $X$-tree is
a finite tree whose leaves, the vertices of degree $1$, are labelled bijectively by $X$, and whose
other vertices have degree $3$, two such trees being equal when a graph isomorphism maps each leaf
to the leaf with the same label; and for $Y \subseteq X$ with at least two taxa, $T|_Y$ is the
binary phylogenetic $Y$-tree whose splits are the pairs $A \cap Y$, $Y \setminus A$ for the splits
$A$, $X \setminus A$ of $T$ (the two sides of an edge) with both $A \cap Y$ and $Y \setminus A$
nonempty, while $T|_Y = T'|_Y$ for all $T$, $T'$ when $Y$ has fewer than two taxa. If $X$ has at
least four taxa and $x_0$ is a taxon such that every set of four taxa containing $x_0$ is contained
in some $Y_j$, then the pattern is decisive for all trees.

Source: Sanderson, McMahon and Steel (2010), Methods, "Context 1: Taxon coverage is fixed a priori",
which states this sufficient condition, without a citation, when $x_0$ is a reference taxon, one in
every $Y_j$; the statement without that assumption, for at least four taxa, and the proof are
derived here. -/
theorem isDecisive_of_forall_subset (hn : 4 ≤ Fintype.card X) {k : ℕ} {Y : Fin k → Finset X}
    (x₀ : X) (h : ∀ q : Finset X, q.card = 4 → x₀ ∈ q → ∃ j, q ⊆ Y j) : IsDecisive Y := by
  intro T T' hTT'
  refine iso_of_displaysQuartet_iff x₀ fun x y z => ?_
  -- A locus holding `x`, `y`, `z` and `x₀`.
  obtain ⟨q, hq, hq4⟩ := exists_superset_card_eq (s := {x, y, z, x₀}) (n := 4)
    card_le_four hn
  obtain ⟨j, hj⟩ := h q hq4 (hq (by simp))
  have hsub : ({x, y, z, x₀} : Finset X) ⊆ Y j := hq.trans hj
  have h2 : 2 ≤ (Y j).card := by
    have := card_le_card hj
    omega
  have hrs := (agree_iff T T' (Y j)).1 (hTT' j)
  rw [displaysQuartet_iff_restrictedSplits T (hsub (by simp)) (hsub (by simp)) (hsub (by simp))
      (hsub (by simp)),
    displaysQuartet_iff_restrictedSplits T' (hsub (by simp)) (hsub (by simp)) (hsub (by simp))
      (hsub (by simp)), hrs]

/-- **The triple-covering bound on the number of loci.** Let $X$ be a finite set of taxa and
$Y_1, \dots, Y_k$ a pattern of taxon coverage, a family of subsets of $X$, $Y_j$ the taxa with data
for the locus $j$. Call it decisive for all trees if any two binary phylogenetic $X$-trees $T$ and
$T'$ with $T|_{Y_j} = T'|_{Y_j}$ for every $j$ are equal. Here a binary phylogenetic $X$-tree is a
finite tree whose leaves, the vertices of degree $1$, are labelled bijectively by $X$, and whose
other vertices have degree $3$, two such trees being equal when a graph isomorphism maps each leaf
to the leaf with the same label; and for $Y \subseteq X$ with at least two taxa, $T|_Y$ is the
binary phylogenetic $Y$-tree whose splits are the pairs $A \cap Y$, $Y \setminus A$ for the splits
$A$, $X \setminus A$ of $T$ (the two sides of an edge) with both $A \cap Y$ and $Y \setminus A$
nonempty, while $T|_Y = T'|_Y$ for all $T$, $T'$ when $Y$ has fewer than two taxa. Let
$n = |X| \ge 4$ and $n_j = |Y_j|$. If the pattern is decisive for all trees, then

$$\sum_{j=1}^{k} \binom{n_j}{3} \ge \binom{n}{3};$$

if moreover $n_j \le m$ for every $j$, then $k \binom{m}{3} \ge \binom{n}{3}$; and if every $Y_j$
has exactly four taxa, then $4k \ge \binom{n}{3}$.

Source: Sanderson, McMahon and Steel (2010), Methods, "Context 1: Taxon coverage is fixed a priori",
Theorem 1, which states the first two for every number of taxa, as
$\sum_j n_j(n_j - 1)(n_j - 2) \ge n(n - 1)(n - 2)$ and $k \ge n(n-1)(n-2) / (m(m-1)(m-2))$, with its
proof in Appendix: Proofs, which counts the sets of three taxa; and Methods, "Definitions", which
states that a family of sets of four taxa decisive for all trees has size at least cubic in $n$. The
hypothesis $n \ge 4$, a correction of Theorem 1, the third bound, as the case $m = 4$, and the proof
of the triple condition behind the count are derived here. -/
theorem choose_three_le_sum_of_isDecisive (hn : 4 ≤ Fintype.card X) {k : ℕ}
    {Y : Fin k → Finset X} (hY : IsDecisive Y) :
    (Fintype.card X).choose 3 ≤ ∑ j, (Y j).card.choose 3 ∧
      (∀ m, (∀ j, (Y j).card ≤ m) → (Fintype.card X).choose 3 ≤ k * m.choose 3) ∧
      ((∀ j, (Y j).card = 4) → (Fintype.card X).choose 3 ≤ 4 * k) := by
  have hsum : (Fintype.card X).choose 3 ≤ ∑ j, (Y j).card.choose 3 := by
    have hcover : (univ : Finset X).powersetCard 3 ⊆
        (univ : Finset (Fin k)).biUnion fun j => (Y j).powersetCard 3 := by
      intro t ht
      obtain ⟨-, ht3⟩ := mem_powersetCard.1 ht
      obtain ⟨j, hj⟩ := exists_subset_of_isDecisive hn hY ht3
      exact mem_biUnion.2 ⟨j, mem_univ j, mem_powersetCard.2 ⟨hj, ht3⟩⟩
    calc (Fintype.card X).choose 3 = ((univ : Finset X).powersetCard 3).card := by
          rw [card_powersetCard, card_univ]
      _ ≤ ((univ : Finset (Fin k)).biUnion fun j => (Y j).powersetCard 3).card :=
          card_le_card hcover
      _ ≤ ∑ j, ((Y j).powersetCard 3).card := card_biUnion_le
      _ = ∑ j, (Y j).card.choose 3 := by simp only [card_powersetCard]
  have hm : ∀ m, (∀ j, (Y j).card ≤ m) → (Fintype.card X).choose 3 ≤ k * m.choose 3 := by
    intro m hm
    calc (Fintype.card X).choose 3 ≤ ∑ j, (Y j).card.choose 3 := hsum
      _ ≤ ∑ _j : Fin k, m.choose 3 := sum_le_sum fun j _ => Nat.choose_le_choose 3 (hm j)
      _ = k * m.choose 3 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨hsum, hm, fun h4 => ?_⟩
  have := hm 4 fun j => (h4 j).le
  rw [show (4 : ℕ).choose 3 = 4 by decide] at this
  omega


end

end Domains.Biology.Phylogenetics.TaxonCoverageDecisiveness
