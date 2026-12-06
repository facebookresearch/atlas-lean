/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import MathlibExt.Combinatorics.Enumerative.DisjointFamilies
public import MathlibExt.Combinatorics.Poset.LinearExtensionCount
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Labeled histories of at-most-r-furcating trees

A rooted leaf-labeled tree in which every internal node has at least two children, a *labeled
topology*, is recorded by its clusters, the sets of leaves below its nodes: a hierarchy on its leaf
set (`Cslib.Bioinformatics.Phylogenetics.Splits.IsHierarchy`), a family of nonempty sets of
leaves containing the whole leaf set and every singleton, any two of which are nested or disjoint
(Dress, Moulton, Steel and Wu 2009, §2.2). Its internal nodes are the clusters of at
least two leaves (`internalNodes`), ordered by inclusion, that is, by descent. A *labeled
history* of the tree is a linear extension of its internal nodes (`labeledHistories`): an ordering
of the internal nodes, from the most recent, in which every node comes after the nodes below it.
With simultaneous events, a *tie-permitting labeled history* with `z` events is a surjective
strictly monotone map from the internal nodes onto `{0, …, z - 1}` (`tiePermittingHistories`).
A tree is *at-most-`r`-furcating* when every internal node has at most `r` children
(`IsAtMostFurcating`); it always has at least two (`two_le_card_children`).

Following Dickey and Rosenberg (2026), Propositions 1, 2 and 10 (numbering of the preprint):

* `totalLabeledHistories_one`, `totalLabeledHistories_eq_sum`: the total number `A_r(n)` of
  labeled histories of the at-most-`r`-furcating labeled topologies on `n` leaves satisfies
  `A_r(1) = 1` and `A_r(n) = ∑_{i=2}^{min(n, r)} C(n, i) A_r(n + 1 - i)` for `n ≥ 2`;
* `card_labeledHistories_eq_div`: a labeled topology `T` has
  `w(T)! / ∏_{v ∈ V⁰(T)} w(v)` labeled histories, where `w(v)` counts the internal nodes below
  `v` (`v` included) and `w(T)` all of them;
* `totalTiePermittingHistories_one`, `totalTiePermittingHistories_eq_sum`: the total number
  `S_r(n)` of tie-permitting labeled histories satisfies `S_r(1) = 1` and, for `n ≥ 2`,
  `S_r(n) = ∑ₓ n! / ([∏_{j=2}^r (j!)^{x_j} x_j!] (n - ∑ j x_j)!) · S_r(n - ∑ (j - 1) x_j)`,
  over the `(x_2, …, x_r)` with `2 ≤ ∑ j x_j ≤ n`;
* `labeledHistories_atMostFurcating`: the three statements together.

The recursions read a history backwards from the leaves. Its most recent event merges some
disjoint groups of the current lineages, each of between `2` and `r` of them; peeling it off
(`FinPoset.card_linearExtensions_eq_sum_minimal`,
`FinPoset.card_strictSurjections_succ_eq_sum_minimal`) leaves a history of a tree whose leaves are
the lineages after the event. The proofs count trees over an arbitrary set of disjoint lineages.
An event is a nonempty family of disjoint groups of lineages (`Finset.disjointFamilies`), and the
events with `x_j` groups of `j` lineages number the multinomial coefficient of the source
(`Finset.card_disjointFamiliesOfType_eq`). The count for a fixed topology is the hook-length
formula for rooted forests, `FinPoset.card_linearExtensions_mul_prod`.

## References

* E. H. Dickey and N. A. Rosenberg, *Labeled histories and maximally probable labeled topologies
  with multifurcation*, Discrete Applied Mathematics 391 (2026), 192–203,
  https://doi.org/10.1016/j.dam.2026.04.032; preprint arXiv:2511.16799v1, Propositions 1, 2
  and 10.
* A. Dress, V. Moulton, M. Steel and T. Wu, *Species, clusters and the 'tree of life': a
  graph-theoretic perspective*, arXiv:0908.2885v1 (2009), §2.2 (rooted trees and hierarchies).
-/

@[expose] public section

open Finset
open scoped Nat

namespace Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories

variable {α : Type*} [DecidableEq α]

open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)

/-- **Internal nodes of a labeled topology.** For a labeled topology on a finite set $\alpha$,
recorded by its clusters $H$ (a hierarchy on $\alpha$), the internal nodes are the clusters with
at least two leaves (the root among them when $\alpha$ has at least two elements). They are
ordered by inclusion of clusters, that is, by descent: $u \subseteq v$ when $u$ is descended from
$v$. -/
def internalNodes (H : Finset (Finset α)) : Finset (Finset α) :=
  H.filter fun C => 1 < #C

/-- **Children of a node.** In a labeled topology on a finite set $\alpha$, recorded by its
clusters $H$, the children of the node with cluster $C$ are the maximal clusters of $H$ strictly
contained in $C$. -/
noncomputable def children (H : Finset (Finset α)) (C : Finset α) : Finset (Finset α) :=
  FinPoset.maximalElements (H.filter (· ⊂ C))

/-- **At-most-$r$-furcating labeled topology.** A labeled topology on a finite set $\alpha$,
recorded by its clusters $H$, is at-most-$r$-furcating when every internal node has at most $r$
children (it always has at least two, by `two_le_card_children`). -/
def IsAtMostFurcating (r : ℕ) (H : Finset (Finset α)) : Prop :=
  ∀ C ∈ internalNodes H, #(children H C) ≤ r

/-- **At-most-$r$-furcating labeled topologies.** For a finite set $\alpha$ and $r \in \mathbb{N}$,
the finite set of the at-most-$r$-furcating labeled topologies on the leaf set $\alpha$, each
recorded by its clusters: the hierarchies $H$ on $\alpha$ in which every member with at least two
elements has at most $r$ children. -/
noncomputable def atMostFurcatingTopologies (α : Type*) [Fintype α] [DecidableEq α] (r : ℕ) :
    Finset (Finset (Finset α)) := by
  classical
  exact univ.filter fun H => IsHierarchy univ H ∧ IsAtMostFurcating r H

/-- **Labeled histories of a labeled topology.** For a labeled topology $H$ with $w$ internal
nodes, the labeled histories are the linear extensions of the internal nodes ordered by descent:
the bijections $f$ from the internal nodes to $\{0, 1, \dots, w-1\}$ such that $f(u) < f(v)$
whenever $u$ is descended from $v$ and $u \ne v$, which list the internal nodes from the most
recent. -/
noncomputable def labeledHistories (H : Finset (Finset α)) :
    Finset (internalNodes H → Fin (Fintype.card (internalNodes H))) :=
  FinPoset.linearExtensions (internalNodes H)

/-- **Tie-permitting labeled histories.** For a labeled topology $H$ and $z \in \mathbb{N}$, a
labeled history of $H$ with $z$ events, simultaneous events permitted, is a surjective map $f$
from the internal nodes of $H$ onto $\{0, 1, \dots, z - 1\}$ such that $f(u) < f(v)$ whenever $u$
is descended from $v$ and $u \ne v$; the internal nodes with one value form an event. -/
noncomputable def tiePermittingHistories (H : Finset (Finset α)) (z : ℕ) :
    Finset (internalNodes H → Fin z) :=
  FinPoset.strictSurjections (internalNodes H) z

/-- **Number of tie-permitting labeled histories.** For a labeled topology $H$ with $w$ internal
nodes, the number of its labeled histories with simultaneous events permitted, over all numbers
$z \le w$ of events (there are none with more events than internal nodes, by
`FinPoset.card_strictSurjections_eq_zero`). -/
noncomputable def numTiePermittingHistories (H : Finset (Finset α)) : ℕ :=
  ∑ z ∈ range (#(internalNodes H) + 1), #(tiePermittingHistories H z)

/-- **Total number of labeled histories, $A_r(n)$.** For $r, n \in \mathbb{N}$, the total number
of labeled histories, without simultaneous events, of all the at-most-$r$-furcating labeled
topologies with leaf set $\{0, 1, \dots, n-1\}$. -/
noncomputable def totalLabeledHistories (r n : ℕ) : ℕ :=
  ∑ H ∈ atMostFurcatingTopologies (Fin n) r, #(labeledHistories H)

/-- **Total number of tie-permitting labeled histories, $S_r(n)$.** For $r, n \in \mathbb{N}$, the
total number of labeled histories, with simultaneous events permitted, of all the
at-most-$r$-furcating labeled topologies with leaf set $\{0, 1, \dots, n-1\}$. -/
noncomputable def totalTiePermittingHistories (r n : ℕ) : ℕ :=
  ∑ H ∈ atMostFurcatingTopologies (Fin n) r, numTiePermittingHistories H

/-- **Internal nodes of a subtree, $w(v)$.** For a labeled topology $H$ and a node $v$ of it,
the number of internal nodes of $H$ in the subtree rooted at $v$, $v$ included when it is
internal: the internal nodes whose clusters are contained in that of $v$. -/
def subtreeInternalCount (H : Finset (Finset α)) (v : Finset α) : ℕ :=
  #((internalNodes H).filter (· ⊆ v))

/-! ### Basic properties -/

omit [DecidableEq α] in
/-- **Membership in the internal nodes.** A set $C$ of leaves is an internal node of the labeled
topology with clusters $H$ if and only if $C \in H$ and $C$ has at least two elements. -/
theorem mem_internalNodes {H : Finset (Finset α)} {C : Finset α} :
    C ∈ internalNodes H ↔ C ∈ H ∧ 1 < #C := by
  simp [internalNodes]

/-- **Membership in the children.** In the labeled topology with clusters $H$, a set $D$ of leaves
is a child of the node with cluster $C$ if and only if $D \in H$, $D \subsetneq C$, and every
$E \in H$ with $D \subseteq E \subsetneq C$ equals $D$. -/
theorem mem_children {H : Finset (Finset α)} {C D : Finset α} :
    D ∈ children H C ↔ D ∈ H ∧ D ⊂ C ∧ ∀ E ∈ H, E ⊂ C → D ⊆ E → E = D := by
  rw [children, FinPoset.mem_maximalElements, mem_filter]
  constructor
  · rintro ⟨⟨hD, hDC⟩, h⟩
    exact ⟨hD, hDC, fun E hE hEC hDE => h E (mem_filter.2 ⟨hE, hEC⟩) hDE⟩
  · rintro ⟨hD, hDC, h⟩
    exact ⟨⟨hD, hDC⟩, fun E hE hDE => h E (mem_filter.1 hE).1 (mem_filter.1 hE).2 hDE⟩

/-- **Every internal node has at least two children.** In a labeled topology on a finite set
$\alpha$, recorded by its clusters $H$ (a hierarchy on $\alpha$), every internal node has at least
two children. -/
theorem two_le_card_children [Fintype α] {H : Finset (Finset α)} (hH : IsHierarchy univ H)
    {C : Finset α} (hC : C ∈ internalNodes H) : 2 ≤ #(children H C) := by
  classical
  obtain ⟨hCH, hC1⟩ := mem_internalNodes.1 hC
  obtain ⟨-, -, hsing, -⟩ := hH
  -- the child above a leaf `a` of `C`
  have hchild : ∀ a ∈ C, ∃ D ∈ children H C, a ∈ D := by
    intro a ha
    have haC : ({a} : Finset α) ∈ H.filter (· ⊂ C) := by
      refine mem_filter.2 ⟨hsing a (mem_univ a),
        ssubset_of_subset_of_ne (singleton_subset_iff.2 ha) ?_⟩
      rintro rfl
      simp at hC1
    obtain ⟨D, haD, hD⟩ := (H.filter (· ⊂ C)).exists_le_maximal haC
    refine ⟨D, (FinPoset.mem_maximalElements _ _).2 ⟨hD.1, fun E hE hDE =>
      le_antisymm (hD.2 hE hDE) hDE⟩, singleton_subset_iff.1 haD⟩
  obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < #C)
  obtain ⟨D₁, hD₁, haD₁⟩ := hchild a ha
  have hD₁C := (mem_children.1 hD₁).2.1
  obtain ⟨b, hbC, hbD₁⟩ := exists_of_ssubset hD₁C
  obtain ⟨D₂, hD₂, hbD₂⟩ := hchild b hbC
  refine one_lt_card.2 ⟨D₁, hD₁, D₂, hD₂, ?_⟩
  rintro rfl
  exact hbD₁ hbD₂

/-! ### Trees over a set of lineages

To read a history backwards, we consider trees whose leaves are an arbitrary family `L` of
disjoint nonempty sets of leaves (the lineages present at some time): their clusters are unions
of lineages. A labeled topology is such a tree over the singletons. -/

/-- A family of disjoint nonempty sets: the lineages present at some time. -/
private def IsLineages (L : Finset (Finset α)) : Prop :=
  (∀ B ∈ L, B.Nonempty) ∧ ∀ B ∈ L, ∀ B' ∈ L, B ≠ B' → Disjoint B B'

/-- The clusters of a tree whose leaves are the lineages `L`. -/
private structure IsTreeOver (L H : Finset (Finset α)) : Prop where
  sub : L ⊆ H
  root_mem : L.biUnion id ∈ H
  nonempty : ∀ C ∈ H, C.Nonempty
  subset_root : ∀ C ∈ H, C ⊆ L.biUnion id
  eq_of_subset : ∀ C ∈ H, ∀ B ∈ L, C ⊆ B → C = B
  laminar : ∀ C ∈ H, ∀ D ∈ H, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D

/-- Every node has at most `r` children. -/
private def AtMost (r : ℕ) (H : Finset (Finset α)) : Prop :=
  ∀ C ∈ H, #(children H C) ≤ r

/-- The at-most-`r`-furcating trees over the lineages `L`. -/
private noncomputable def treesOver [Fintype α] (r : ℕ) (L : Finset (Finset α)) :
    Finset (Finset (Finset α)) := by
  classical
  exact univ.filter fun H => IsTreeOver L H ∧ AtMost r H

private theorem mem_treesOver [Fintype α] {r : ℕ} {L H : Finset (Finset α)} :
    H ∈ treesOver r L ↔ IsTreeOver L H ∧ AtMost r H := by
  classical
  simp [treesOver]

/-- The lineages inside a set of leaves. -/
private def blocksIn (L : Finset (Finset α)) (C : Finset α) : Finset (Finset α) :=
  L.filter (· ⊆ C)

/-- The sets that a most recent event can create from the lineages `L`: nonempty families of
disjoint unions of between `2` and `r` lineages. -/
private noncomputable def events [Fintype α] (r : ℕ) (L : Finset (Finset α)) :
    Finset (Finset (Finset α)) := by
  classical
  exact univ.filter fun M => M.Nonempty ∧
    (∀ C ∈ M, (∀ x ∈ C, ∃ B ∈ L, x ∈ B ∧ B ⊆ C) ∧ 2 ≤ #(blocksIn L C) ∧ #(blocksIn L C) ≤ r) ∧
    ∀ C ∈ M, ∀ D ∈ M, C ≠ D → Disjoint C D

private theorem mem_events [Fintype α] {r : ℕ} {L M : Finset (Finset α)} :
    M ∈ events r L ↔ M.Nonempty ∧
      (∀ C ∈ M, (∀ x ∈ C, ∃ B ∈ L, x ∈ B ∧ B ⊆ C) ∧ 2 ≤ #(blocksIn L C) ∧
        #(blocksIn L C) ≤ r) ∧
      ∀ C ∈ M, ∀ D ∈ M, C ≠ D → Disjoint C D := by
  classical
  simp [events]

/-- The lineages after the event `M`. -/
private def afterEvent (L M : Finset (Finset α)) : Finset (Finset α) :=
  L.filter (fun B => Disjoint B (M.biUnion id)) ∪ M

/-- The tree over the lineages after the event `M` left by a tree `H` over `L`. -/
private def contract (L M H : Finset (Finset α)) : Finset (Finset α) :=
  H.filter fun C => C ∉ L ∨ Disjoint C (M.biUnion id)

private theorem mem_afterEvent {L M : Finset (Finset α)} {B : Finset α} :
    B ∈ afterEvent L M ↔ (B ∈ L ∧ ∀ C ∈ M, Disjoint B C) ∨ B ∈ M := by
  simp [afterEvent, disjoint_biUnion_right]

private theorem mem_contract {L M H : Finset (Finset α)} {C : Finset α} :
    C ∈ contract L M H ↔ C ∈ H ∧ (C ∉ L ∨ ∀ D ∈ M, Disjoint C D) := by
  simp [contract, disjoint_biUnion_right]

namespace IsTreeOver

variable {L H : Finset (Finset α)}

private theorem isLineages (hH : IsTreeOver L H) : IsLineages L := by
  refine ⟨fun B hB => hH.nonempty B (hH.sub hB), fun B hB B' hB' hne => ?_⟩
  rcases hH.laminar B (hH.sub hB) B' (hH.sub hB') with h | h | h
  · exact absurd (hH.eq_of_subset B (hH.sub hB) B' hB' h) hne
  · exact absurd (hH.eq_of_subset B' (hH.sub hB') B hB h).symm hne
  · exact h

/-- Every cluster is a union of lineages. -/
private theorem exists_block (hH : IsTreeOver L H) {C : Finset α} (hC : C ∈ H) {x : α}
    (hx : x ∈ C) : ∃ B ∈ L, x ∈ B ∧ B ⊆ C := by
  obtain ⟨B, hB, hxB⟩ := mem_biUnion.1 (hH.subset_root C hC hx)
  refine ⟨B, hB, hxB, ?_⟩
  rcases hH.laminar C hC B (hH.sub hB) with h | h | h
  · rw [hH.eq_of_subset C hC B hB h]
  · exact h
  · exact absurd hxB (disjoint_left.1 h hx)

/-- No cluster lies strictly inside a lineage. -/
private theorem children_block (hH : IsTreeOver L H) {B : Finset α} (hB : B ∈ L) :
    children H B = ∅ := by
  refine eq_empty_of_forall_notMem fun D hD => ?_
  obtain ⟨hDH, hDB, -⟩ := mem_children.1 hD
  exact hDB.ne (hH.eq_of_subset D hDH B hB hDB.subset)

end IsTreeOver

omit [DecidableEq α] in
/-- A lineage meeting a union of lineages lies inside it. -/
private theorem subset_of_not_disjoint {L : Finset (Finset α)} (hL : IsLineages L)
    {C : Finset α} (hC : ∀ x ∈ C, ∃ B ∈ L, x ∈ B ∧ B ⊆ C) {B : Finset α} (hB : B ∈ L)
    (hBC : ¬ Disjoint B C) : B ⊆ C := by
  obtain ⟨x, hxB, hxC⟩ := not_disjoint_iff.1 hBC
  obtain ⟨B', hB', hxB', hB'C⟩ := hC x hxC
  by_cases h : B = B'
  · exact h ▸ hB'C
  · exact absurd hxB' (disjoint_left.1 (hL.2 B hB B' hB' h) hxB)

omit [DecidableEq α] in
/-- A lineage contained in another is that lineage. -/
private theorem eq_of_subset_of_isLineages {L : Finset (Finset α)} (hL : IsLineages L)
    {B B' : Finset α} (hB : B ∈ L) (hB' : B' ∈ L) (h : B ⊆ B') : B = B' := by
  by_contra hne
  obtain ⟨x, hx⟩ := hL.1 B hB
  exact disjoint_left.1 (hL.2 B hB B' hB' hne) hx (h hx)

/-- If there are at least two lineages, the root is none of them. -/
private theorem root_notMem {L : Finset (Finset α)} (hL : IsLineages L) (h2 : 2 ≤ #L) :
    L.biUnion id ∉ L := by
  intro hU
  obtain ⟨B, hB, hne⟩ := exists_mem_ne (by omega : 1 < #L) (L.biUnion id)
  obtain ⟨x, hx⟩ := hL.1 B hB
  have hxU : x ∈ L.biUnion id := mem_biUnion.2 ⟨B, hB, hx⟩
  exact disjoint_left.1 (hL.2 B hB _ hU hne) hx hxU

/-- A union of lineages that is not a lineage contains at least two of them. -/
private theorem two_le_card_blocksIn {L : Finset (Finset α)} {C : Finset α}
    (hCne : C.Nonempty) (hC : ∀ x ∈ C, ∃ B ∈ L, x ∈ B ∧ B ⊆ C) (hCL : C ∉ L) :
    2 ≤ #(blocksIn L C) := by
  by_contra h
  have h1 : #(blocksIn L C) ≤ 1 := by omega
  obtain ⟨x, hx⟩ := hCne
  obtain ⟨B, hB, hxB, hBC⟩ := hC x hx
  have hBin : B ∈ blocksIn L C := mem_filter.2 ⟨hB, hBC⟩
  have hCB : C ⊆ B := by
    intro y hy
    obtain ⟨B', hB', hyB', hB'C⟩ := hC y hy
    rw [card_le_one.1 h1 B' (mem_filter.2 ⟨hB', hB'C⟩) B hBin] at hyB'
    exact hyB'
  exact hCL (subset_antisymm hCB hBC ▸ hB)

section Events

variable {r : ℕ} {L H E M : Finset (Finset α)}

private theorem mem_minimal {L H : Finset (Finset α)} {C : Finset α} :
    C ∈ FinPoset.minimalElements (H \ L) ↔
      C ∈ H ∧ C ∉ L ∧ ∀ D ∈ H, D ∉ L → D ⊆ C → D = C := by
  rw [FinPoset.mem_minimalElements, mem_sdiff]
  constructor
  · rintro ⟨⟨hC, hCL⟩, h⟩
    exact ⟨hC, hCL, fun D hD hDL hDC => h D (mem_sdiff.2 ⟨hD, hDL⟩) hDC⟩
  · rintro ⟨hC, hCL, h⟩
    exact ⟨⟨hC, hCL⟩, fun D hD hDC => h D (mem_sdiff.1 hD).1 (mem_sdiff.1 hD).2 hDC⟩

/-- The children of a node of the most recent event are the lineages inside it. -/
private theorem children_eq_blocksIn (hH : IsTreeOver L H) {C : Finset α}
    (hC : C ∈ FinPoset.minimalElements (H \ L)) : children H C = blocksIn L C := by
  obtain ⟨hCH, hCL, hmin⟩ := mem_minimal.1 hC
  have hfilter : H.filter (· ⊂ C) = blocksIn L C := by
    ext D
    simp only [blocksIn, mem_filter]
    constructor
    · rintro ⟨hD, hDC⟩
      by_cases hDL : D ∈ L
      · exact ⟨hDL, hDC.subset⟩
      · exact absurd (hmin D hD hDL hDC.subset) hDC.ne
    · rintro ⟨hDL, hDC⟩
      exact ⟨hH.sub hDL, ssubset_of_subset_of_ne hDC fun h => hCL (h ▸ hDL)⟩
  rw [children, hfilter]
  ext D
  rw [FinPoset.mem_maximalElements]
  constructor
  · exact fun h => h.1
  · intro hD
    refine ⟨hD, fun D' hD' hDD' => ?_⟩
    exact (eq_of_subset_of_isLineages hH.isLineages (mem_filter.1 hD).1 (mem_filter.1 hD').1
      hDD').symm

/-- Removing lineages from a tree only removes children. -/
private theorem children_subset_of_subset (hH : IsTreeOver L H) {H' : Finset (Finset α)}
    (hsub : H' ⊆ H) (hrem : ∀ D ∈ H, D ∉ H' → D ∈ L) (C : Finset α) :
    children H' C ⊆ children H C := by
  intro D hD
  obtain ⟨hDH', hDC, hmax⟩ := mem_children.1 hD
  refine mem_children.2 ⟨hsub hDH', hDC, fun D' hD' hD'C hDD' => ?_⟩
  by_cases h : D' ∈ H'
  · exact hmax D' h hD'C hDD'
  · exact (hH.eq_of_subset D (hsub hDH') D' (hrem D' hD' h) hDD').symm

private theorem atMost_contract (hH : IsTreeOver L H) (hr : AtMost r H) :
    AtMost r (contract L E H) := by
  intro C hC
  refine (card_le_card
    (children_subset_of_subset hH (fun C hC => (mem_contract.1 hC).1) ?_ C)).trans
      (hr C (mem_contract.1 hC).1)
  intro D hD hD'
  by_contra hDL
  exact hD' (mem_contract.2 ⟨hD, Or.inl hDL⟩)

private theorem union_contract (hLH : L ⊆ H) : contract L E H ∪ L = H := by
  ext C
  rw [mem_union, mem_contract]
  constructor
  · rintro (⟨h, -⟩ | h)
    · exact h
    · exact hLH h
  · intro hC
    by_cases hCL : C ∈ L
    · exact Or.inr hCL
    · exact Or.inl ⟨hC, Or.inl hCL⟩

private theorem contract_sdiff : contract L E H \ afterEvent L E = (H \ L) \ E := by
  ext C
  simp only [mem_sdiff, mem_contract, mem_afterEvent]
  constructor
  · rintro ⟨⟨hC, hc⟩, hn⟩
    refine ⟨⟨hC, fun hCL => ?_⟩, fun hCE => hn (Or.inr hCE)⟩
    rcases hc with h | h
    · exact h hCL
    · exact hn (Or.inl ⟨hCL, h⟩)
  · rintro ⟨⟨hC, hCL⟩, hCE⟩
    refine ⟨⟨hC, Or.inl hCL⟩, ?_⟩
    rintro (⟨h, -⟩ | h)
    · exact hCL h
    · exact hCE h

variable [Fintype α]

/-- The nodes of a most recent event form an event. -/
private theorem mem_events_of_minimal (hH : IsTreeOver L H) (hr : AtMost r H)
    (hE : E ⊆ FinPoset.minimalElements (H \ L)) (hEne : E.Nonempty) : E ∈ events r L := by
  refine mem_events.2 ⟨hEne, fun C hC => ?_, fun C hC D hD hCD => ?_⟩
  · obtain ⟨hCH, hCL, -⟩ := mem_minimal.1 (hE hC)
    refine ⟨fun x hx => hH.exists_block hCH hx, ?_, ?_⟩
    · exact two_le_card_blocksIn (hH.nonempty C hCH)
        (fun x hx => hH.exists_block hCH hx) hCL
    · rw [← children_eq_blocksIn hH (hE hC)]
      exact hr C hCH
  · obtain ⟨hCH, hCL, hCmin⟩ := mem_minimal.1 (hE hC)
    obtain ⟨hDH, hDL, hDmin⟩ := mem_minimal.1 (hE hD)
    rcases hH.laminar C hCH D hDH with h | h | h
    · exact absurd (hDmin C hCH hCL h) hCD
    · exact absurd (hCmin D hDH hDL h).symm hCD
    · exact h

/-- No node of an event is a lineage. -/
private theorem notMem_of_mem_events (hL : IsLineages L) (hM : M ∈ events r L) {C : Finset α}
    (hC : C ∈ M) : C ∉ L := by
  intro hCL
  have h2 := ((mem_events.1 hM).2.1 C hC).2.1
  have h1 : #(blocksIn L C) ≤ 1 := by
    refine card_le_one.2 fun B hB B' hB' => ?_
    rw [eq_of_subset_of_isLineages hL (mem_filter.1 hB).1 hCL (mem_filter.1 hB).2,
      eq_of_subset_of_isLineages hL (mem_filter.1 hB').1 hCL (mem_filter.1 hB').2]
  omega

private theorem nonempty_of_mem_events (hL : IsLineages L) (hM : M ∈ events r L) {C : Finset α}
    (hC : C ∈ M) : C.Nonempty := by
  have h2 := ((mem_events.1 hM).2.1 C hC).2.1
  obtain ⟨B, hB⟩ := card_pos.1 (by omega : 0 < #(blocksIn L C))
  exact (hL.1 B (mem_filter.1 hB).1).mono (mem_filter.1 hB).2

/-- The lineages after an event are disjoint and nonempty. -/
private theorem isLineages_afterEvent (hL : IsLineages L) (hM : M ∈ events r L) :
    IsLineages (afterEvent L M) := by
  refine ⟨fun B hB => ?_, fun B hB B' hB' hne => ?_⟩
  · rcases mem_afterEvent.1 hB with ⟨hBL, -⟩ | hBM
    · exact hL.1 B hBL
    · exact nonempty_of_mem_events hL hM hBM
  · rcases mem_afterEvent.1 hB with ⟨hBL, hBd⟩ | hBM <;>
      rcases mem_afterEvent.1 hB' with ⟨hBL', hBd'⟩ | hBM'
    · exact hL.2 B hBL B' hBL' hne
    · exact hBd B' hBM'
    · exact (hBd' B hBM).symm
    · exact (mem_events.1 hM).2.2 B hBM B' hBM' hne

/-- An event leaves the leaves below the lineages unchanged. -/
private theorem biUnion_afterEvent (hL : IsLineages L) (hM : M ∈ events r L) :
    (afterEvent L M).biUnion id = L.biUnion id := by
  ext x
  simp only [mem_biUnion, id]
  constructor
  · rintro ⟨B, hB, hxB⟩
    rcases mem_afterEvent.1 hB with ⟨hBL, -⟩ | hBM
    · exact ⟨B, hBL, hxB⟩
    · obtain ⟨B', hB', hxB', -⟩ := ((mem_events.1 hM).2.1 B hBM).1 x hxB
      exact ⟨B', hB', hxB'⟩
  · rintro ⟨B, hBL, hxB⟩
    by_cases hd : ∀ C ∈ M, Disjoint B C
    · exact ⟨B, mem_afterEvent.2 (Or.inl ⟨hBL, hd⟩), hxB⟩
    · simp only [not_forall] at hd
      obtain ⟨C, hC, hBC⟩ := hd
      exact ⟨C, mem_afterEvent.2 (Or.inr hC),
        subset_of_not_disjoint hL ((mem_events.1 hM).2.1 C hC).1 hBL hBC hxB⟩

/-- An event of `#M` nodes merging `∑_{C ∈ M} #(blocksIn L C)` lineages: the number of lineages
after it. -/
private theorem card_afterEvent (hL : IsLineages L) (hM : M ∈ events r L) :
    #(afterEvent L M) + ∑ C ∈ M, #(blocksIn L C) = #L + #M := by
  classical
  have hdisj : Disjoint (L.filter fun B => Disjoint B (M.biUnion id)) M := by
    rw [disjoint_left]
    intro C hC hCM
    exact notMem_of_mem_events hL hM hCM (mem_filter.1 hC).1
  have hneg : L.filter (fun B => ¬ Disjoint B (M.biUnion id)) = M.biUnion (blocksIn L) := by
    ext B
    simp only [mem_filter, mem_biUnion, blocksIn, disjoint_biUnion_right, id]
    constructor
    · rintro ⟨hBL, hd⟩
      simp only [not_forall] at hd
      obtain ⟨C, hC, hBC⟩ := hd
      exact ⟨C, hC, hBL, subset_of_not_disjoint hL ((mem_events.1 hM).2.1 C hC).1 hBL hBC⟩
    · rintro ⟨C, hC, hBL, hBC⟩
      refine ⟨hBL, fun h => ?_⟩
      obtain ⟨x, hx⟩ := hL.1 B hBL
      exact disjoint_left.1 (h C hC) hx (hBC hx)
  have hpair : (M : Set (Finset α)).PairwiseDisjoint (blocksIn L) := by
    intro C hC D hD hCD
    rw [Function.onFun, disjoint_left]
    intro B hBC hBD
    obtain ⟨x, hx⟩ := hL.1 B (mem_filter.1 hBC).1
    exact disjoint_left.1 ((mem_events.1 hM).2.2 C hC D hD hCD) ((mem_filter.1 hBC).2 hx)
      ((mem_filter.1 hBD).2 hx)
  rw [afterEvent, card_union_of_disjoint hdisj, ← card_biUnion hpair, ← hneg]
  have := card_filter_add_card_filter_not (s := L) (fun B => Disjoint B (M.biUnion id))
  omega

/-- A tree over `L` with a nonempty set `E` of nodes of its most recent event leaves a tree over
the lineages after the event. -/
private theorem isTreeOver_contract (hH : IsTreeOver L H)
    (hE : E ⊆ FinPoset.minimalElements (H \ L)) (hEv : E ∈ events r L) :
    IsTreeOver (afterEvent L E) (contract L E H) := by
  have hL := hH.isLineages
  have hEne := (mem_events.1 hEv).1
  have hU := biUnion_afterEvent hL hEv
  have hsub : contract L E H ⊆ H := fun C hC => (mem_contract.1 hC).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    rcases mem_afterEvent.1 hB with ⟨hBL, hBd⟩ | hBE
    · exact mem_contract.2 ⟨hH.sub hBL, Or.inr hBd⟩
    · obtain ⟨hBH, hBL, -⟩ := mem_minimal.1 (hE hBE)
      exact mem_contract.2 ⟨hBH, Or.inl hBL⟩
  · rw [hU]
    refine mem_contract.2 ⟨hH.root_mem, Or.inl fun hUL => ?_⟩
    obtain ⟨C, hC⟩ := hEne
    obtain ⟨hCH, hCL, -⟩ := mem_minimal.1 (hE hC)
    rw [← hH.eq_of_subset C hCH _ hUL (hH.subset_root C hCH)] at hUL
    exact hCL hUL
  · exact fun C hC => hH.nonempty C (hsub hC)
  · rw [hU]
    exact fun C hC => hH.subset_root C (hsub hC)
  · intro C hC B hB hCB
    obtain ⟨hCH, hCc⟩ := mem_contract.1 hC
    rcases mem_afterEvent.1 hB with ⟨hBL, -⟩ | hBE
    · exact hH.eq_of_subset C hCH B hBL hCB
    · obtain ⟨-, -, hBmin⟩ := mem_minimal.1 (hE hBE)
      by_cases hCL : C ∈ L
      · rcases hCc with h | h
        · exact absurd hCL h
        · obtain ⟨x, hx⟩ := hH.nonempty C hCH
          exact absurd (hCB hx) (disjoint_left.1 (h B hBE) hx)
      · exact hBmin C hCH hCL hCB
  · exact fun C hC D hD => hH.laminar C (hsub hC) D (hsub hD)

variable {H' : Finset (Finset α)}

/-- A lineage is nested in or disjoint from every cluster of a tree over the lineages after an
event. -/
private theorem laminar_block (hL : IsLineages L) (hM : M ∈ events r L)
    (hH' : IsTreeOver (afterEvent L M) H') {B : Finset α} (hB : B ∈ L) {D : Finset α}
    (hD : D ∈ H') : B ⊆ D ∨ D ⊆ B ∨ Disjoint B D := by
  by_cases hd : ∀ C ∈ M, Disjoint B C
  · exact hH'.laminar B (hH'.sub (mem_afterEvent.2 (Or.inl ⟨hB, hd⟩))) D hD
  · simp only [not_forall] at hd
    obtain ⟨K, hK, hBK⟩ := hd
    have hBK' := subset_of_not_disjoint hL ((mem_events.1 hM).2.1 K hK).1 hB hBK
    have hKa : K ∈ afterEvent L M := mem_afterEvent.2 (Or.inr hK)
    rcases hH'.laminar K (hH'.sub hKa) D hD with h | h | h
    · exact Or.inl (hBK'.trans h)
    · rw [hH'.eq_of_subset D hD K hKa h]
      exact Or.inl hBK'
    · exact Or.inr (Or.inr (h.mono_left hBK'))

/-- Adding back the lineages merged by an event gives a tree over the lineages before it. -/
private theorem isTreeOver_union (hL : IsLineages L) (hM : M ∈ events r L)
    (hH' : IsTreeOver (afterEvent L M) H') : IsTreeOver L (H' ∪ L) := by
  have hU := biUnion_afterEvent hL hM
  refine ⟨subset_union_right, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hU]
    exact mem_union_left _ hH'.root_mem
  · intro C hC
    rcases mem_union.1 hC with h | h
    · exact hH'.nonempty C h
    · exact hL.1 C h
  · intro C hC
    rcases mem_union.1 hC with h | h
    · rw [← hU]
      exact hH'.subset_root C h
    · exact subset_biUnion_of_mem id h
  · intro C hC B hB hCB
    rcases mem_union.1 hC with h | h
    · obtain ⟨x, hx⟩ := hH'.nonempty C h
      obtain ⟨B', hB', -, hB'C⟩ := hH'.exists_block h hx
      rcases mem_afterEvent.1 hB' with ⟨hB'L, -⟩ | hB'M
      · have e := eq_of_subset_of_isLineages hL hB'L hB (hB'C.trans hCB)
        subst e
        exact subset_antisymm hCB hB'C
      · exfalso
        have h2 := ((mem_events.1 hM).2.1 B' hB'M).2.1
        obtain ⟨B₁, hB₁, B₂, hB₂, hne⟩ := one_lt_card.1 (by omega : 1 < #(blocksIn L B'))
        have e₁ := eq_of_subset_of_isLineages hL (mem_filter.1 hB₁).1 hB
          ((mem_filter.1 hB₁).2.trans (hB'C.trans hCB))
        have e₂ := eq_of_subset_of_isLineages hL (mem_filter.1 hB₂).1 hB
          ((mem_filter.1 hB₂).2.trans (hB'C.trans hCB))
        exact hne (e₁.trans e₂.symm)
    · exact eq_of_subset_of_isLineages hL h hB hCB
  · intro C hC D hD
    rcases mem_union.1 hC with hC' | hC' <;> rcases mem_union.1 hD with hD' | hD'
    · exact hH'.laminar C hC' D hD'
    · rcases laminar_block hL hM hH' hD' hC' with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h.symm)
    · exact laminar_block hL hM hH' hC' hD'
    · by_cases hCD : C = D
      · exact Or.inl (hCD ▸ Subset.rfl)
      · exact Or.inr (Or.inr (hL.2 C hC' D hD' hCD))

private theorem atMost_union (hL : IsLineages L) (hM : M ∈ events r L)
    (hH' : IsTreeOver (afterEvent L M) H') (hr : AtMost r H') : AtMost r (H' ∪ L) := by
  have hT := isTreeOver_union hL hM hH'
  intro C hC
  by_cases hCL : C ∈ L
  · rw [hT.children_block hCL, card_empty]
    exact Nat.zero_le _
  have hCH' : C ∈ H' := (mem_union.1 hC).resolve_right hCL
  by_cases hCM : C ∈ M
  · refine (card_le_card fun D hD => ?_).trans ((mem_events.1 hM).2.1 C hCM).2.2
    obtain ⟨hDH, hDC, -⟩ := mem_children.1 hD
    rcases mem_union.1 hDH with h | h
    · exact absurd (hH'.eq_of_subset D h C (mem_afterEvent.2 (Or.inr hCM)) hDC.subset) hDC.ne
    · exact mem_filter.2 ⟨h, hDC.subset⟩
  have hCa : C ∉ afterEvent L M := by
    rw [mem_afterEvent]
    rintro (⟨h, -⟩ | h)
    · exact hCL h
    · exact hCM h
  refine (card_le_card fun D hD => ?_).trans (hr C hCH')
  obtain ⟨hDH, hDC, hmax⟩ := mem_children.1 hD
  have hDH' : D ∈ H' := by
    rcases mem_union.1 hDH with h | hDL
    · exact h
    by_contra hDH'
    have hnk : ¬ ∀ K ∈ M, Disjoint D K :=
      fun hd => hDH' (hH'.sub (mem_afterEvent.2 (Or.inl ⟨hDL, hd⟩)))
    simp only [not_forall] at hnk
    obtain ⟨K, hK, hDK⟩ := hnk
    have hDK' := subset_of_not_disjoint hL ((mem_events.1 hM).2.1 K hK).1 hDL hDK
    have hKa : K ∈ afterEvent L M := mem_afterEvent.2 (Or.inr hK)
    have hKH := hH'.sub hKa
    rcases hH'.laminar K hKH C hCH' with h | h | h
    · have hKC : K ⊂ C := ssubset_of_subset_of_ne h fun e => hCa (by rw [← e]; exact hKa)
      have e := hmax K (mem_union_left _ hKH) hKC hDK'
      exact notMem_of_mem_events hL hM hK (by rw [e]; exact hDL)
    · exact hCa (by rw [hH'.eq_of_subset C hCH' K hKa h]; exact hKa)
    · obtain ⟨x, hx⟩ := hL.1 D hDL
      exact disjoint_left.1 h (hDK' hx) (hDC.subset hx)
  exact mem_children.2 ⟨hDH', hDC, fun E hE hEC hDE => hmax E (mem_union_left _ hE) hEC hDE⟩

private theorem subset_minimal_union (hL : IsLineages L) (hM : M ∈ events r L)
    (hH' : IsTreeOver (afterEvent L M) H') :
    M ⊆ FinPoset.minimalElements ((H' ∪ L) \ L) := by
  intro C hC
  have hCa : C ∈ afterEvent L M := mem_afterEvent.2 (Or.inr hC)
  refine mem_minimal.2 ⟨mem_union_left _ (hH'.sub hCa), notMem_of_mem_events hL hM hC,
    fun D hD hDL hDC => ?_⟩
  exact hH'.eq_of_subset D ((mem_union.1 hD).resolve_right hDL) C hCa hDC

private theorem contract_union (hL : IsLineages L) (hM : M ∈ events r L)
    (hH' : IsTreeOver (afterEvent L M) H') : contract L M (H' ∪ L) = H' := by
  ext C
  rw [mem_contract, mem_union]
  constructor
  · rintro ⟨hC | hCL, hc⟩
    · exact hC
    · rcases hc with h | h
      · exact absurd hCL h
      · exact hH'.sub (mem_afterEvent.2 (Or.inl ⟨hCL, h⟩))
  · intro hC
    refine ⟨Or.inl hC, ?_⟩
    by_cases hCL : C ∈ L
    · refine Or.inr fun D hD => ?_
      by_contra hCD
      have hCD' := subset_of_not_disjoint hL ((mem_events.1 hM).2.1 D hD).1 hCL hCD
      have e := hH'.eq_of_subset C hC D (mem_afterEvent.2 (Or.inr hD)) hCD'
      exact notMem_of_mem_events hL hM hD (by rw [← e]; exact hCL)
    · exact Or.inl hCL

/-- **Reading off the most recent event.** A tree over the lineages `L` with a nonempty set `E` of
nodes of its most recent event is the same as an event `M = E` of `L` with a tree over the
lineages after it: the tree loses the lineages that `E` merges, and its internal nodes lose `E`. -/
private theorem sum_treesOver_sum_minimal (hL : IsLineages L)
    (φ : Finset (Finset α) → Finset (Finset α) → ℕ) :
    ∑ H ∈ treesOver r L, ∑ E ∈ (FinPoset.minimalElements (H \ L)).powerset with E.Nonempty,
        φ E ((H \ L) \ E) =
      ∑ M ∈ events r L, ∑ H' ∈ treesOver r (afterEvent L M), φ M (H' \ afterEvent L M) := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2, contract L p.2 p.1⟩) (fun q _ => ⟨q.2 ∪ L, q.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨H, E⟩ hp
    rw [mem_sigma] at hp ⊢
    obtain ⟨hH, hE⟩ := hp
    obtain ⟨hHt, hr⟩ := mem_treesOver.1 hH
    obtain ⟨hEsub, hEne⟩ := mem_filter.1 hE
    have hEv := mem_events_of_minimal hHt hr (mem_powerset.1 hEsub) hEne
    exact ⟨hEv, mem_treesOver.2
      ⟨isTreeOver_contract hHt (mem_powerset.1 hEsub) hEv, atMost_contract hHt hr⟩⟩
  · rintro ⟨M, H'⟩ hq
    rw [mem_sigma] at hq ⊢
    obtain ⟨hM, hH'⟩ := hq
    obtain ⟨hH't, hr⟩ := mem_treesOver.1 hH'
    exact ⟨mem_treesOver.2 ⟨isTreeOver_union hL hM hH't, atMost_union hL hM hH't hr⟩,
      mem_filter.2 ⟨mem_powerset.2 (subset_minimal_union hL hM hH't), (mem_events.1 hM).1⟩⟩
  · rintro ⟨H, E⟩ hp
    obtain ⟨hH, -⟩ := mem_sigma.1 hp
    rw [union_contract (mem_treesOver.1 hH).1.sub]
  · rintro ⟨M, H'⟩ hq
    obtain ⟨hM, hH'⟩ := mem_sigma.1 hq
    rw [contract_union hL hM (mem_treesOver.1 hH').1]
  · rintro ⟨H, E⟩ -
    rw [contract_sdiff]

end Events

/-! ### Counting histories over a set of lineages -/

/-- The number of tie-permitting histories of a finite set of internal nodes. -/
private noncomputable def numTie (s : Finset (Finset α)) : ℕ :=
  ∑ z ∈ range (#s + 1), #(FinPoset.strictSurjections s z)

/-- The number of histories of a finite set of internal nodes. -/
private noncomputable def numLin (s : Finset (Finset α)) : ℕ :=
  #(FinPoset.linearExtensions s)

private theorem numTie_eq_sum {s : Finset (Finset α)} (hs : s.Nonempty) :
    numTie s = ∑ E ∈ (FinPoset.minimalElements s).powerset with E.Nonempty, numTie (s \ E) :=
  FinPoset.sum_card_strictSurjections_eq_sum_minimal s hs

private theorem numLin_eq_sum {s : Finset (Finset α)} (hs : s.Nonempty) :
    numLin s = ∑ E ∈ (FinPoset.minimalElements s).powerset with E.Nonempty,
      (if #E = 1 then numLin (s \ E) else 0) := by
  rw [sum_powerset_nonempty_eq_sum_singleton _ _ fun E _ hE => by
      simp only [show #E ≠ 1 by omega, ↓reduceIte],
    numLin, FinPoset.card_linearExtensions_eq_sum_minimal s hs]
  refine sum_congr rfl fun x _ => ?_
  simp only [card_singleton, ↓reduceIte]
  rw [numLin, sdiff_singleton_eq_erase]

omit [DecidableEq α] in
private theorem numTie_empty : numTie (∅ : Finset (Finset α)) = 1 := by
  have : FinPoset.strictSurjections (∅ : Finset (Finset α)) 0 = univ := by
    ext σ
    simp only [FinPoset.mem_strictSurjections, mem_univ, iff_true]
    exact ⟨fun b => b.elim0, fun a => (notMem_empty _ a.2).elim⟩
  rw [numTie, card_empty, zero_add, sum_range_one, this, card_univ]
  exact Fintype.card_eq_one_iff.2 ⟨fun a => (notMem_empty _ a.2).elim,
    fun f => funext fun a => (notMem_empty _ a.2).elim⟩

omit [DecidableEq α] in
private theorem numLin_empty : numLin (∅ : Finset (Finset α)) = 1 :=
  FinPoset.card_linearExtensions_of_isEmpty _


/-! ### Events as families of sets of lineages -/

private theorem biUnion_blocksIn {L : Finset (Finset α)} {C : Finset α}
    (hC : ∀ x ∈ C, ∃ B ∈ L, x ∈ B ∧ B ⊆ C) : (blocksIn L C).biUnion id = C := by
  ext x
  simp only [mem_biUnion, blocksIn, mem_filter, id]
  constructor
  · rintro ⟨B, ⟨-, hBC⟩, hxB⟩
    exact hBC hxB
  · intro hx
    obtain ⟨B, hB, hxB, hBC⟩ := hC x hx
    exact ⟨B, ⟨hB, hBC⟩, hxB⟩

private theorem blocksIn_biUnion {L : Finset (Finset α)} (hL : IsLineages L)
    {S : Finset (Finset α)} (hS : S ⊆ L) : blocksIn L (S.biUnion id) = S := by
  ext B
  simp only [blocksIn, mem_filter]
  constructor
  · rintro ⟨hBL, hBS⟩
    obtain ⟨x, hx⟩ := hL.1 B hBL
    obtain ⟨B', hB', hxB'⟩ := mem_biUnion.1 (hBS hx)
    by_cases h : B = B'
    · exact h ▸ hB'
    · exact absurd hxB' (disjoint_left.1 (hL.2 B hBL B' (hS hB') h) hx)
  · intro hB
    exact ⟨hS hB, subset_biUnion_of_mem id hB⟩

section Families

variable [Fintype α] {r : ℕ} {L : Finset (Finset α)}

private theorem image_blocksIn_mem (hL : IsLineages L) {M : Finset (Finset α)}
    (hM : M ∈ events r L) :
    M.image (blocksIn L) ∈ (disjointFamilies L (Icc 2 r)).filter (·.Nonempty) := by
  obtain ⟨hMne, hMC, hMd⟩ := mem_events.1 hM
  refine mem_filter.2 ⟨mem_disjointFamilies.2 ⟨fun S hS => ?_, fun S hS => ?_,
    fun S hS T hT hST => ?_⟩, hMne.image _⟩
  · obtain ⟨C, -, rfl⟩ := mem_image.1 hS
    exact filter_subset _ _
  · obtain ⟨C, hC, rfl⟩ := mem_image.1 hS
    exact mem_Icc.2 (hMC C hC).2
  · obtain ⟨C, hC, rfl⟩ := mem_image.1 hS
    obtain ⟨D, hD, rfl⟩ := mem_image.1 hT
    have hCD : C ≠ D := fun h => hST (h ▸ rfl)
    rw [disjoint_left]
    intro B hBC hBD
    obtain ⟨x, hx⟩ := hL.1 B (mem_filter.1 hBC).1
    exact disjoint_left.1 (hMd C hC D hD hCD) ((mem_filter.1 hBC).2 hx) ((mem_filter.1 hBD).2 hx)

private theorem image_biUnion_mem (hL : IsLineages L) {F : Finset (Finset (Finset α))}
    (hF : F ∈ (disjointFamilies L (Icc 2 r)).filter (·.Nonempty)) :
    F.image (fun S => S.biUnion id) ∈ events r L := by
  obtain ⟨hF', hFne⟩ := mem_filter.1 hF
  obtain ⟨hFL, hFs, hFd⟩ := mem_disjointFamilies.1 hF'
  refine mem_events.2 ⟨hFne.image _, fun C hC => ?_, fun C hC D hD hCD => ?_⟩
  · obtain ⟨S, hS, rfl⟩ := mem_image.1 hC
    rw [blocksIn_biUnion hL (hFL S hS)]
    refine ⟨fun x hx => ?_, mem_Icc.1 (hFs S hS)⟩
    obtain ⟨B, hB, hxB⟩ := mem_biUnion.1 hx
    exact ⟨B, hFL S hS hB, hxB, subset_biUnion_of_mem id hB⟩
  · obtain ⟨S, hS, rfl⟩ := mem_image.1 hC
    obtain ⟨T, hT, rfl⟩ := mem_image.1 hD
    have hST : S ≠ T := fun h => hCD (h ▸ rfl)
    rw [disjoint_left]
    intro x hxS hxT
    obtain ⟨B, hB, hxB⟩ := mem_biUnion.1 hxS
    obtain ⟨B', hB', hxB'⟩ := mem_biUnion.1 hxT
    by_cases h : B = B'
    · subst h
      exact disjoint_left.1 (hFd S hS T hT hST) hB hB'
    · exact disjoint_left.1 (hL.2 B (hFL S hS hB) B' (hFL T hT hB') h) hxB hxB'

/-- Events of `L` are the nonempty families of disjoint sets of between `2` and `r` lineages. -/
private theorem sum_events_eq_sum_families (hL : IsLineages L) (g : ℕ → ℕ → ℕ) :
    ∑ M ∈ events r L, g #M (∑ C ∈ M, #(blocksIn L C)) =
      ∑ F ∈ (disjointFamilies L (Icc 2 r)).filter (·.Nonempty), g #F (∑ S ∈ F, #S) := by
  have hinj : ∀ M ∈ events r L, Set.InjOn (blocksIn L) M := by
    intro M hM C hC D hD h
    have hC' := ((mem_events.1 hM).2.1 C hC).1
    have hD' := ((mem_events.1 hM).2.1 D hD).1
    rw [← biUnion_blocksIn hC', ← biUnion_blocksIn hD']
    exact congrArg (fun S => S.biUnion id) h
  refine sum_nbij' (fun M => M.image (blocksIn L)) (fun F => F.image fun S => S.biUnion id)
    (fun M hM => image_blocksIn_mem hL hM) (fun F hF => image_biUnion_mem hL hF)
    (fun M hM => ?_) (fun F hF => ?_) (fun M hM => ?_)
  · rw [image_image]
    refine (image_congr fun C hC => ?_).trans image_id
    exact biUnion_blocksIn ((mem_events.1 hM).2.1 C hC).1
  · rw [image_image]
    refine (image_congr fun S hS => ?_).trans image_id
    exact blocksIn_biUnion hL ((mem_disjointFamilies.1 (mem_filter.1 hF).1).1 S hS)
  · rw [card_image_of_injOn (hinj M hM), sum_image (hinj M hM)]

/-- The number of lineages after an event, from its family of merged lineages. -/
private theorem card_afterEvent_eq (hL : IsLineages L) {M : Finset (Finset α)}
    (hM : M ∈ events r L) :
    #(afterEvent L M) = #L + #M - ∑ C ∈ M, #(blocksIn L C) := by
  have := card_afterEvent hL hM
  omega

/-- An event of `#M` nodes merges at least `2 #M` lineages. -/
private theorem two_mul_card_le {M : Finset (Finset α)} (hM : M ∈ events r L) :
    2 * #M ≤ ∑ C ∈ M, #(blocksIn L C) := by
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun C hC => ((mem_events.1 hM).2.1 C hC).2.1

end Families

section Totals

variable [Fintype α]

/-- The number of tie-permitting histories of the trees over the lineages `L`. -/
private noncomputable def totalTie (r : ℕ) (L : Finset (Finset α)) : ℕ :=
  ∑ H ∈ treesOver r L, numTie (H \ L)

/-- The number of histories of the trees over the lineages `L`. -/
private noncomputable def totalLin (r : ℕ) (L : Finset (Finset α)) : ℕ :=
  ∑ H ∈ treesOver r L, numLin (H \ L)

/-- With at least two lineages, every tree has an internal node. -/
private theorem nonempty_sdiff {r : ℕ} {L H : Finset (Finset α)} (h2 : 2 ≤ #L)
    (hH : H ∈ treesOver r L) : (H \ L).Nonempty := by
  have hT := (mem_treesOver.1 hH).1
  exact ⟨_, mem_sdiff.2 ⟨hT.root_mem, root_notMem hT.isLineages h2⟩⟩

/-- **Most recent events, simultaneity permitted.** -/
private theorem totalTie_eq_sum {r : ℕ} {L : Finset (Finset α)} (hL : IsLineages L)
    (h2 : 2 ≤ #L) :
    totalTie r L = ∑ M ∈ events r L, totalTie r (afterEvent L M) := by
  rw [totalTie, sum_congr rfl fun H hH => numTie_eq_sum (nonempty_sdiff h2 hH)]
  exact sum_treesOver_sum_minimal hL fun _ R => numTie R

/-- **Most recent events, without simultaneity.** -/
private theorem totalLin_eq_sum {r : ℕ} {L : Finset (Finset α)} (hL : IsLineages L)
    (h2 : 2 ≤ #L) :
    totalLin r L = ∑ M ∈ events r L with #M = 1, totalLin r (afterEvent L M) := by
  rw [totalLin, sum_congr rfl fun H hH => numLin_eq_sum (nonempty_sdiff h2 hH),
    sum_treesOver_sum_minimal hL fun E R => if #E = 1 then numLin R else 0, sum_filter]
  refine sum_congr rfl fun M _ => ?_
  split_ifs
  · rfl
  · exact sum_const_zero

/-- Over a single lineage, the only tree is that lineage. -/
private theorem treesOver_singleton {r : ℕ} {B : Finset α} (hB : B.Nonempty) :
    treesOver r {B} = {{B}} := by
  ext H
  rw [mem_treesOver, mem_singleton]
  constructor
  · rintro ⟨hT, -⟩
    refine subset_antisymm (fun C hC => ?_) hT.sub
    have hCB : C ⊆ B := by simpa using hT.subset_root C hC
    exact mem_singleton.2 (hT.eq_of_subset C hC B (mem_singleton_self B) hCB)
  · rintro rfl
    refine ⟨⟨Subset.rfl, by simp, by simpa using hB, by simp, by simp, by simp⟩, ?_⟩
    intro C hC
    rw [mem_singleton] at hC
    subst hC
    have : children {C} C = ∅ := by
      refine eq_empty_of_forall_notMem fun D hD => ?_
      obtain ⟨hD, hDC, -⟩ := mem_children.1 hD
      rw [mem_singleton] at hD
      exact hDC.ne hD
    rw [this, card_empty]
    exact Nat.zero_le _

private theorem totalTie_of_card_eq_one {r : ℕ} {L : Finset (Finset α)} (hL : IsLineages L)
    (h1 : #L = 1) : totalTie r L = 1 := by
  obtain ⟨B, rfl⟩ := card_eq_one.1 h1
  rw [totalTie, treesOver_singleton (hL.1 B (mem_singleton_self B)), sum_singleton, sdiff_self,
    bot_eq_empty, numTie_empty]

private theorem totalLin_of_card_eq_one {r : ℕ} {L : Finset (Finset α)} (hL : IsLineages L)
    (h1 : #L = 1) : totalLin r L = 1 := by
  obtain ⟨B, rfl⟩ := card_eq_one.1 h1
  rw [totalLin, treesOver_singleton (hL.1 B (mem_singleton_self B)), sum_singleton, sdiff_self,
    bot_eq_empty, numLin_empty]

private theorem treesOver_empty {r : ℕ} : treesOver r (∅ : Finset (Finset α)) = ∅ := by
  refine eq_empty_of_forall_notMem fun H hH => ?_
  have hT := (mem_treesOver.1 hH).1
  obtain ⟨x, hx⟩ := hT.nonempty _ hT.root_mem
  simp at hx

/-- **Most recent events, without simultaneity, counted by their size.** If the number of
histories over fewer lineages than `L` depends only on that number, as `A`, then the histories
over `L` number `∑_{i=2}^{min(#L, r)} C(#L, i) A(#L + 1 - i)`. -/
private theorem totalLin_eq_sum_choose {r : ℕ} {L : Finset (Finset α)} (hL : IsLineages L)
    (h2 : 2 ≤ #L) (A : ℕ → ℕ)
    (ih : ∀ L' : Finset (Finset α), IsLineages L' → #L' < #L → totalLin r L' = A #L') :
    totalLin r L = ∑ i ∈ Icc 2 (min #L r), (#L).choose i * A (#L + 1 - i) := by
  rw [totalLin_eq_sum hL h2, sum_filter]
  have hterm : ∀ M ∈ events r L, (if #M = 1 then totalLin r (afterEvent L M) else 0) =
      (fun m t => if m = 1 then A (#L + m - t) else 0) #M (∑ C ∈ M, #(blocksIn L C)) := by
    intro M hM
    simp only
    split_ifs with h1
    · have hc := card_afterEvent hL hM
      have h2M := two_mul_card_le hM
      rw [ih _ (isLineages_afterEvent hL hM) (by omega), card_afterEvent_eq hL hM]
    · rfl
  rw [sum_congr rfl hterm,
    sum_events_eq_sum_families hL (fun m t => if m = 1 then A (#L + m - t) else 0), sum_filter,
    ← (show (range (#L + 1)).filter (· ∈ Icc 2 r) = Icc 2 (min #L r) by
      ext i
      simp only [mem_filter, mem_range, mem_Icc, le_min_iff]
      omega)]
  simp_rw [← smul_eq_mul ((#L).choose _)]
  rw [← sum_disjointFamilies_card_eq_one L fun t => A (#L + 1 - t)]
  refine sum_congr rfl fun F _ => ?_
  by_cases h1 : #F = 1
  · have hne : F.Nonempty := card_pos.1 (by omega)
    simp only [hne, h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte, ite_self]

/-- The families with `x_j` merging groups of `j` lineages, for `j ∈ {2, …, r}`, are nonempty
exactly when at least two lineages merge. -/
private theorem sum_ne_zero_iff_two_le {r : ℕ} (x : Icc 2 r → ℕ) :
    ∑ j, x j ≠ 0 ↔ 2 ≤ ∑ j : Icc 2 r, (j : ℕ) * x j := by
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero h
    have h2 := (mem_Icc.1 j.2).1
    calc 2 ≤ (j : ℕ) * 1 := by omega
      _ ≤ (j : ℕ) * x j := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.2 hj)
      _ ≤ ∑ j : Icc 2 r, (j : ℕ) * x j :=
        single_le_sum (f := fun j : Icc 2 r => (j : ℕ) * x j) (fun _ _ => Nat.zero_le _)
          (mem_univ j)
  · intro h h0
    have hx0 : ∀ j, x j = 0 := fun j => (sum_eq_zero_iff.1 h0) j (mem_univ j)
    simp [hx0] at h

/-- **Most recent events, simultaneity permitted, counted by their type.** If the number of
tie-permitting histories over fewer lineages than `L` depends only on that number, as `S`, then
those over `L` number `∑ₓ #L! / (∏_j (j!)^{x_j} x_j! · (#L - ∑ j x_j)!) · S(#L - ∑ (j - 1) x_j)`. -/
private theorem totalTie_eq_sum_types {r : ℕ} {L : Finset (Finset α)} (hL : IsLineages L)
    (h2 : 2 ≤ #L) (S : ℕ → ℕ)
    (ih : ∀ L' : Finset (Finset α), IsLineages L' → #L' < #L → totalTie r L' = S #L') :
    totalTie r L =
      ∑ x ∈ (Fintype.piFinset fun _ : Icc 2 r => range (#L + 1)) with
          2 ≤ ∑ j : Icc 2 r, (j : ℕ) * x j ∧ ∑ j : Icc 2 r, (j : ℕ) * x j ≤ #L,
        (#L)! / ((∏ j : Icc 2 r, ((j : ℕ)! ^ x j * (x j)!)) *
            (#L - ∑ j : Icc 2 r, (j : ℕ) * x j)!) *
          S (#L - ∑ j : Icc 2 r, ((j : ℕ) - 1) * x j) := by
  have hI : 0 ∉ Icc 2 r := by simp
  rw [totalTie_eq_sum hL h2]
  have hterm : ∀ M ∈ events r L, totalTie r (afterEvent L M) =
      (fun m t => S (#L + m - t)) #M (∑ C ∈ M, #(blocksIn L C)) := by
    intro M hM
    have hc := card_afterEvent hL hM
    have h2M := two_mul_card_le hM
    have hMne := (mem_events.1 hM).1.card_pos
    rw [ih _ (isLineages_afterEvent hL hM) (by omega), card_afterEvent_eq hL hM]
  have hne : ∀ F ∈ disjointFamilies L (Icc 2 r),
      (if F.Nonempty then (fun m t => S (#L + m - t)) #F (∑ T ∈ F, #T) else 0) =
        (fun m t => if m = 0 then 0 else S (#L + m - t)) #F (∑ T ∈ F, #T) := by
    intro F _
    by_cases h : F.Nonempty
    · simp [h, h.card_pos.ne']
    · simp [not_nonempty_iff_eq_empty.1 h]
  have hX : ((Fintype.piFinset fun _ : Icc 2 r => range (#L + 1)).filter fun x =>
        2 ≤ ∑ j : Icc 2 r, (j : ℕ) * x j ∧ ∑ j : Icc 2 r, (j : ℕ) * x j ≤ #L) =
      (((Fintype.piFinset fun _ : Icc 2 r => range (#L + 1)).filter fun x =>
        ∑ j : Icc 2 r, (j : ℕ) * x j ≤ #L).filter fun x => ∑ j, x j ≠ 0) := by
    ext x
    simp only [mem_filter, sum_ne_zero_iff_two_le]
    tauto
  rw [sum_congr rfl hterm, sum_events_eq_sum_families hL (fun m t => S (#L + m - t)), sum_filter,
    sum_congr rfl hne,
    sum_disjointFamilies_eq_sum_blockType hI L (fun m t => if m = 0 then 0 else S (#L + m - t)),
    hX]
  conv_rhs => rw [sum_filter]
  refine sum_congr rfl fun x hx => ?_
  have hle := (mem_filter.1 hx).2
  by_cases h0 : ∑ j, x j = 0
  · simp only [h0, ↓reduceIte, ne_eq, not_true_eq_false, smul_zero]
  have hsub : ∑ j : Icc 2 r, ((j : ℕ) - 1) * x j + ∑ j, x j = ∑ j : Icc 2 r, (j : ℕ) * x j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have := (mem_Icc.1 j.2).1
    rw [← Nat.succ_mul]
    congr 1
    omega
  simp only [h0, ↓reduceIte, ne_eq, not_false_eq_true, smul_eq_mul]
  rw [card_disjointFamiliesOfType_eq hI L x hle]
  congr 2
  omega

end Totals

/-! ### Labeled topologies are the trees over the leaves -/

/-- The leaves, as lineages. -/
private def leaves (α : Type*) [Fintype α] : Finset (Finset α) :=
  univ.map ⟨fun a => {a}, singleton_injective⟩

omit [DecidableEq α] in
private theorem mem_leaves [Fintype α] {C : Finset α} : C ∈ leaves α ↔ ∃ a, C = {a} := by
  simp [leaves, eq_comm]

omit [DecidableEq α] in
private theorem card_leaves [Fintype α] : #(leaves α) = Fintype.card α := by
  simp [leaves]

omit [DecidableEq α] in
private theorem isLineages_leaves [Fintype α] : IsLineages (leaves α) := by
  refine ⟨fun B hB => ?_, fun B hB B' hB' hne => ?_⟩
  · obtain ⟨a, rfl⟩ := mem_leaves.1 hB
    exact singleton_nonempty a
  · obtain ⟨a, rfl⟩ := mem_leaves.1 hB
    obtain ⟨b, rfl⟩ := mem_leaves.1 hB'
    rw [disjoint_singleton]
    exact fun h => hne (h ▸ rfl)

private theorem biUnion_leaves [Fintype α] : (leaves α).biUnion id = univ := by
  ext a
  simp only [mem_biUnion, mem_leaves, id, mem_univ, iff_true]
  exact ⟨{a}, ⟨a, rfl⟩, mem_singleton_self a⟩

private theorem isTreeOver_leaves_iff [Fintype α] {H : Finset (Finset α)} :
    IsTreeOver (leaves α) H ↔ IsHierarchy univ H := by
  constructor
  · intro hT
    refine ⟨biUnion_leaves (α := α) ▸ hT.root_mem, fun C hC => ⟨hT.nonempty C hC, subset_univ C⟩,
      fun a _ => hT.sub (mem_leaves.2 ⟨a, rfl⟩), hT.laminar⟩
  · rintro ⟨hroot, hne, hsing, hlam⟩
    refine ⟨fun B hB => ?_, biUnion_leaves (α := α) ▸ hroot, fun C hC => (hne C hC).1,
      fun C _ => ?_, fun C hC B hB hCB => ?_, hlam⟩
    · obtain ⟨a, rfl⟩ := mem_leaves.1 hB
      exact hsing a (mem_univ a)
    · rw [biUnion_leaves]
      exact subset_univ C
    · obtain ⟨a, rfl⟩ := mem_leaves.1 hB
      exact (hne C hC).1.subset_singleton_iff.1 hCB

private theorem sdiff_leaves [Fintype α] {H : Finset (Finset α)} (hH : IsHierarchy univ H) :
    H \ leaves α = internalNodes H := by
  ext C
  rw [mem_sdiff, mem_internalNodes, mem_leaves]
  refine and_congr_right fun hC => ?_
  have hpos := (hH.2.1 C hC).1.card_pos
  rw [← card_eq_one]
  omega

private theorem treesOver_leaves [Fintype α] {r : ℕ} :
    treesOver r (leaves α) = atMostFurcatingTopologies α r := by
  classical
  ext H
  rw [mem_treesOver]
  simp only [atMostFurcatingTopologies, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hT, hr⟩
    exact ⟨isTreeOver_leaves_iff.1 hT, fun C hC => hr C (mem_internalNodes.1 hC).1⟩
  · rintro ⟨hH, hr⟩
    refine ⟨isTreeOver_leaves_iff.2 hH, fun C hC => ?_⟩
    by_cases hC1 : 1 < #C
    · exact hr C (mem_internalNodes.2 ⟨hC, hC1⟩)
    · have hpos := (hH.2.1 C hC).1.card_pos
      obtain ⟨a, rfl⟩ := card_eq_one.1 (by omega : #C = 1)
      rw [(isTreeOver_leaves_iff.2 hH).children_block (mem_leaves.2 ⟨a, rfl⟩), card_empty]
      exact Nat.zero_le _

/-- For a finite type `α` with decidable equality, the sum of `g` of the internal nodes over the
at-most-`r`-furcating labeled topologies on `α` is the sum of `g` of the non-leaf clusters over the
at-most-`r`-furcating trees over the leaves. -/
private theorem sum_atMostFurcatingTopologies_eq_sum_treesOver [Fintype α] (r : ℕ)
    (g : Finset (Finset α) → ℕ) :
    ∑ H ∈ atMostFurcatingTopologies α r, g (internalNodes H) =
      ∑ H ∈ treesOver r (leaves α), g (H \ leaves α) := by
  rw [← treesOver_leaves]
  exact sum_congr rfl fun H hH =>
    congrArg g (sdiff_leaves (isTreeOver_leaves_iff.1 (mem_treesOver.1 hH).1)).symm

private theorem totalLabeledHistories_eq_totalLin (r n : ℕ) :
    totalLabeledHistories r n = totalLin r (leaves (Fin n)) :=
  sum_atMostFurcatingTopologies_eq_sum_treesOver r numLin

private theorem totalTiePermittingHistories_eq_totalTie (r n : ℕ) :
    totalTiePermittingHistories r n = totalTie r (leaves (Fin n)) :=
  sum_atMostFurcatingTopologies_eq_sum_treesOver r numTie

/-- **A count over lineages depends only on their number.** Let `T` count over every family of sets
in any finite type with decidable equality, with `T ∅ = 0` and `T L = 1` over one lineage, and
over lineages `L` with `2 ≤ #L` let `T L = Φ G #L` for every `G` with `T L' = G #L'` over all
lineages `L'` of the same type with `#L' < #L`. Then `T L = T (leaves (Fin k))` over every `k` lineages `L`. -/
private theorem eq_leaves_of_recursion
    (T : ∀ {β : Type} [Fintype β] [DecidableEq β], Finset (Finset β) → ℕ) (Φ : (ℕ → ℕ) → ℕ → ℕ)
    (h0 : ∀ {β : Type} [Fintype β] [DecidableEq β], T (∅ : Finset (Finset β)) = 0)
    (h1 : ∀ {β : Type} [Fintype β] [DecidableEq β] {L : Finset (Finset β)}, IsLineages L →
      #L = 1 → T L = 1)
    (hrec : ∀ {β : Type} [Fintype β] [DecidableEq β] {L : Finset (Finset β)}, IsLineages L →
      2 ≤ #L → ∀ G : ℕ → ℕ,
        (∀ L' : Finset (Finset β), IsLineages L' → #L' < #L → T L' = G #L') → T L = Φ G #L)
    (k : ℕ) :
    ∀ {β : Type} [Fintype β] [DecidableEq β] (L : Finset (Finset β)), IsLineages L → #L = k →
      T L = T (leaves (Fin k)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro β _ _ L hL hk
  have hleaves : #(leaves (Fin k)) = k := by rw [card_leaves, Fintype.card_fin]
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · rw [card_eq_zero.1 hk, card_eq_zero.1 hleaves, h0, h0]
    · rw [h1 hL hk, h1 isLineages_leaves hleaves]
  · rw [hrec hL (hk ▸ hk2) (fun m => T (leaves (Fin m)))
        fun L' hL' h' => ih #L' (hk ▸ h') L' hL' rfl,
      hrec isLineages_leaves (by omega) (fun m => T (leaves (Fin m)))
        fun L' hL' h' => ih #L' (by omega) L' hL' rfl, hk, hleaves]

/-- Over `k` lineages, the number of histories is `A_r(k)`. -/
private theorem totalLin_eq_totalLabeledHistories (r k : ℕ) :
    ∀ {β : Type} [Fintype β] [DecidableEq β] (L : Finset (Finset β)), IsLineages L → #L = k →
      totalLin r L = totalLabeledHistories r k := by
  simp only [totalLabeledHistories_eq_totalLin]
  exact eq_leaves_of_recursion (fun L => totalLin r L)
    (fun A k => ∑ i ∈ Icc 2 (min k r), k.choose i * A (k + 1 - i))
    (by intros; rw [totalLin, treesOver_empty, sum_empty]) totalLin_of_card_eq_one
    totalLin_eq_sum_choose k

/-! ### The number of labeled histories -/

/-- **One leaf has one labeled history.** For every $r$, $A_r(1) = 1$: the tree with one leaf has no
internal node and one (empty) labeled history. -/
theorem totalLabeledHistories_one (r : ℕ) : totalLabeledHistories r 1 = 1 := by
  rw [totalLabeledHistories_eq_totalLin,
    totalLin_of_card_eq_one isLineages_leaves (by rw [card_leaves, Fintype.card_fin])]

/-- **Recursion for the total number of labeled histories** (Dickey and Rosenberg, Proposition 1).
For $r \in \mathbb{N}$ and $n \ge 2$, the total number $A_r(n)$ of labeled histories, without
simultaneous events, of the at-most-$r$-furcating labeled topologies on $n$ leaves satisfies
$$A_r(n) = \sum_{i=2}^{\min\{n, r\}} \binom{n}{i} A_r(n + 1 - i).$$ -/
theorem totalLabeledHistories_eq_sum (r : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    totalLabeledHistories r n =
      ∑ i ∈ Icc 2 (min n r), n.choose i * totalLabeledHistories r (n + 1 - i) := by
  have hc : #(leaves (Fin n)) = n := by rw [card_leaves, Fintype.card_fin]
  rw [totalLabeledHistories_eq_totalLin, totalLin_eq_sum_choose isLineages_leaves
    (by rw [hc]; exact hn) _ fun L' hL' _ => totalLin_eq_totalLabeledHistories r _ L' hL' rfl, hc]

/-- **Labeled histories of a fixed topology, product form** (Dickey and Rosenberg,
Proposition 2). For a labeled topology $T$ on a finite leaf set, recorded by its clusters (a
hierarchy), with $w(T)$ internal nodes and $w(v)$ internal nodes
in the subtree rooted at each internal node $v$, the number $N(T)$ of labeled histories of $T$
satisfies $N(T) \cdot \prod_{v \in V^0(T)} w(v) = w(T)!$. -/
theorem card_labeledHistories_mul_prod {H : Finset (Finset α)} [Fintype α]
    (hH : IsHierarchy univ H) :
    #(labeledHistories H) * ∏ v ∈ internalNodes H, subtreeInternalCount H v =
      (#(internalNodes H))! := by
  refine FinPoset.card_linearExtensions_mul_prod (internalNodes H)
    fun x hx y hy z hz hxy hxz => ?_
  obtain ⟨-, hne, -, hlam⟩ := hH
  rcases hlam y (mem_internalNodes.1 hy).1 z (mem_internalNodes.1 hz).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · obtain ⟨a, ha⟩ := (hne x (mem_internalNodes.1 hx).1).1
    exact absurd (hxz ha) (disjoint_left.1 h (hxy ha))

/-- **Labeled histories of a fixed topology** (Dickey and Rosenberg, Proposition 2). For a
labeled topology $T$ on a finite leaf set, recorded by its clusters (a hierarchy), with set of
internal nodes $V^0(T)$, $w(T)$ internal nodes and $w(v)$ internal nodes in the subtree rooted at
$v$ ($v$ included), the number of labeled histories of $T$ is
$$N(T) = \frac{w(T)!}{\prod_{v \in V^0(T)} w(v)}.$$ -/
theorem card_labeledHistories_eq_div {H : Finset (Finset α)} [Fintype α]
    (hH : IsHierarchy univ H) :
    (#(labeledHistories H) : ℚ) =
      (#(internalNodes H))! / ∏ v ∈ internalNodes H, (subtreeInternalCount H v : ℚ) := by
  have hpos : (∏ v ∈ internalNodes H, (subtreeInternalCount H v : ℚ)) ≠ 0 := by
    refine prod_ne_zero_iff.2 fun v hv => ?_
    have : 0 < subtreeInternalCount H v := card_pos.2 ⟨v, mem_filter.2 ⟨hv, Subset.rfl⟩⟩
    positivity
  rw [eq_div_iff hpos]
  exact_mod_cast card_labeledHistories_mul_prod hH

/-! ### The number of tie-permitting labeled histories -/

/-- Over `k` lineages, the number of tie-permitting histories is `S_r(k)`. -/
private theorem totalTie_eq_totalTiePermittingHistories (r k : ℕ) :
    ∀ {β : Type} [Fintype β] [DecidableEq β] (L : Finset (Finset β)), IsLineages L → #L = k →
      totalTie r L = totalTiePermittingHistories r k := by
  simp only [totalTiePermittingHistories_eq_totalTie]
  exact eq_leaves_of_recursion (fun L => totalTie r L)
    (fun S k => ∑ x ∈ (Fintype.piFinset fun _ : Icc 2 r => range (k + 1)) with
        2 ≤ ∑ j : Icc 2 r, (j : ℕ) * x j ∧ ∑ j : Icc 2 r, (j : ℕ) * x j ≤ k,
      k ! / ((∏ j : Icc 2 r, ((j : ℕ)! ^ x j * (x j)!)) * (k - ∑ j : Icc 2 r, (j : ℕ) * x j)!) *
        S (k - ∑ j : Icc 2 r, ((j : ℕ) - 1) * x j))
    (by intros; rw [totalTie, treesOver_empty, sum_empty]) totalTie_of_card_eq_one
    totalTie_eq_sum_types k

/-- **One leaf has one tie-permitting labeled history.** For every $r$, $S_r(1) = 1$. -/
theorem totalTiePermittingHistories_one (r : ℕ) : totalTiePermittingHistories r 1 = 1 := by
  rw [totalTiePermittingHistories_eq_totalTie,
    totalTie_of_card_eq_one isLineages_leaves (by rw [card_leaves, Fintype.card_fin])]

/-- **Recursion for the total number of tie-permitting labeled histories** (Dickey and
Rosenberg, Proposition 10). For $r \in \mathbb{N}$ and $n \ge 2$, the total number $S_r(n)$ of
labeled histories, simultaneous events permitted, of the at-most-$r$-furcating labeled
topologies on $n$ leaves satisfies
$$S_r(n) = \sum_{(x_2, \dots, x_r)} \frac{n!}{\bigl[\prod_{j=2}^r (j!)^{x_j} x_j!\bigr]
\bigl(n - \sum_j j x_j\bigr)!} \, S_r\Bigl(n - \sum_{j=2}^r (j - 1) x_j\Bigr),$$
where the sum is over the tuples $(x_2, \dots, x_r)$ of natural numbers with
$2 \le \sum_{j=2}^r j x_j \le n$, and $x_j$ is the number of simultaneous $j$-mergers of the most
recent event. -/
theorem totalTiePermittingHistories_eq_sum (r : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    (totalTiePermittingHistories r n : ℚ) =
      ∑ x ∈ (Fintype.piFinset fun _ : Icc 2 r => range (n + 1)) with
          2 ≤ ∑ j : Icc 2 r, (j : ℕ) * x j ∧ ∑ j : Icc 2 r, (j : ℕ) * x j ≤ n,
        (n ! : ℚ) / ((∏ j : Icc 2 r, (((j : ℕ)! : ℚ) ^ x j * ((x j)! : ℚ))) *
            ((n - ∑ j : Icc 2 r, (j : ℕ) * x j)! : ℚ)) *
          totalTiePermittingHistories r (n - ∑ j : Icc 2 r, ((j : ℕ) - 1) * x j) := by
  have hc : #(leaves (Fin n)) = n := by rw [card_leaves, Fintype.card_fin]
  rw [totalTiePermittingHistories_eq_totalTie, totalTie_eq_sum_types isLineages_leaves
    (by rw [hc]; exact hn) _ fun L' hL' _ => totalTie_eq_totalTiePermittingHistories r _ L' hL' rfl,
    hc]
  rw [Nat.cast_sum]
  refine sum_congr rfl fun x hx => ?_
  have hle := (mem_filter.1 hx).2.2
  have h := card_disjointFamiliesOfType_mul (by simp : 0 ∉ Icc 2 r) (range n) x
    (by rwa [card_range])
  rw [card_range] at h
  have hdvd : (∏ j : Icc 2 r, ((j : ℕ)! ^ x j * (x j)!)) * (n - ∑ j : Icc 2 r, (j : ℕ) * x j)! ∣
      n ! := ⟨#(disjointFamiliesOfType (range n) (Icc 2 r) x), by rw [← h]; ring⟩
  have hne : (((∏ j : Icc 2 r, ((j : ℕ)! ^ x j * (x j)!)) *
      (n - ∑ j : Icc 2 r, (j : ℕ) * x j)! : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (mul_ne_zero (prod_ne_zero_iff.2 fun j _ =>
      mul_ne_zero (pow_ne_zero _ (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _))
  rw [Nat.cast_mul, Nat.cast_div hdvd hne]
  push_cast
  rfl

/-- **Labeled histories of at-most-$r$-furcating trees** (Dickey and Rosenberg, Propositions 1, 2
and 10). Fix $r \in \mathbb{N}$.
1. Without simultaneous events, the total number $A_r(n)$ of labeled histories of the
   at-most-$r$-furcating labeled topologies on $n$ leaves satisfies $A_r(1) = 1$ and
   $A_r(n) = \sum_{i=2}^{\min\{n, r\}} \binom{n}{i} A_r(n + 1 - i)$ for $n \ge 2$.
2. Without simultaneous events, a labeled topology $T$ on $n \ge 2$ leaves, recorded by its
   clusters (a hierarchy on the leaves), has $N(T) = w(T)! / \prod_{v \in V^0(T)} w(v)$ labeled
   histories, where $V^0(T)$ is the set of internal nodes, $w(T)$ their number and $w(v)$ the
   number of internal nodes in the subtree rooted at $v$ ($v$ included).
3. With simultaneous events permitted, the total number $S_r(n)$ of labeled histories satisfies
   $S_r(1) = 1$ and, for $n \ge 2$,
   $S_r(n) = \sum_{(x_2, \dots, x_r)} \frac{n!}{[\prod_{j=2}^r (j!)^{x_j} x_j!]
   (n - \sum_j j x_j)!} S_r(n - \sum_{j=2}^r (j - 1) x_j)$, over the tuples of natural numbers
   with $2 \le \sum_j j x_j \le n$. -/
theorem labeledHistories_atMostFurcating (r : ℕ) :
    (totalLabeledHistories r 1 = 1 ∧ ∀ n, 2 ≤ n →
      totalLabeledHistories r n =
        ∑ i ∈ Icc 2 (min n r), n.choose i * totalLabeledHistories r (n + 1 - i)) ∧
    (∀ n, 2 ≤ n → ∀ T : Finset (Finset (Fin n)), IsHierarchy univ T →
      (#(labeledHistories T) : ℚ) =
        (#(internalNodes T))! / ∏ v ∈ internalNodes T, (subtreeInternalCount T v : ℚ)) ∧
    (totalTiePermittingHistories r 1 = 1 ∧ ∀ n, 2 ≤ n →
      (totalTiePermittingHistories r n : ℚ) =
        ∑ x ∈ (Fintype.piFinset fun _ : Icc 2 r => range (n + 1)) with
            2 ≤ ∑ j : Icc 2 r, (j : ℕ) * x j ∧ ∑ j : Icc 2 r, (j : ℕ) * x j ≤ n,
          (n ! : ℚ) / ((∏ j : Icc 2 r, (((j : ℕ)! : ℚ) ^ x j * ((x j)! : ℚ))) *
              ((n - ∑ j : Icc 2 r, (j : ℕ) * x j)! : ℚ)) *
            totalTiePermittingHistories r (n - ∑ j : Icc 2 r, ((j : ℕ) - 1) * x j)) := by
  exact ⟨⟨totalLabeledHistories_one r, fun n hn => totalLabeledHistories_eq_sum r hn⟩,
    fun n _ T hT => card_labeledHistories_eq_div hT,
    ⟨totalTiePermittingHistories_one r, fun n hn => totalTiePermittingHistories_eq_sum r hn⟩⟩

end Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories
