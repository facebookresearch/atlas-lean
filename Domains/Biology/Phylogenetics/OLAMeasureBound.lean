/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Order.Lattice.Nat
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
import Mathlib.Data.List.NodupEquivFin

/-!
# The OLA measure is bounded by the rSPR distance

`olaMeasure_bounded_by_rsprDist` bounds the minimum ordered leaf attachment
distance by 28 times the rooted subtree prune and regraft distance.
-/

@[expose] public section

namespace WantedExt

namespace Biology

namespace OLAMeasureBoundWanted

open MathlibExt.Biology.Phylogenetics.TreeCount (PlaneTree)

/-- The taxa appearing in the tree. -/
def taxa {n : ℕ} : PlaneTree (Fin n) → Finset (Fin n)
  | .leaf i => {i}
  | .node l r => taxa l ∪ taxa r

/-- The clusters (clades) of the tree: the taxa below each vertex. -/
def clusters {n : ℕ} : PlaneTree (Fin n) → Finset (Finset (Fin n))
  | .leaf i => {{i}}
  | .node l r => insert (taxa l ∪ taxa r) (clusters l ∪ clusters r)

/-- The restriction `T|S`: prune the leaves outside `S`, suppressing vertices left
with a single child. This is `none` when no leaf survives. -/
def restrict {n : ℕ} (T : PlaneTree (Fin n)) (S : Finset (Fin n)) :
    Option (PlaneTree (Fin n)) :=
  match T with
  | .leaf i => if i ∈ S then some (.leaf i) else none
  | .node l r =>
    match restrict l S, restrict r S with
    | some l', some r' => some (.node l' r')
    | some l', none => some l'
    | none, some r' => some r'
    | none, none => none

/-- The subtree rooted at the sibling of the leaf `x`: the other child subtree of
`x`'s parent. Returns junk when `x` has no sibling in the tree. -/
def siblingSubtree {n : ℕ} : PlaneTree (Fin n) → Fin n → PlaneTree (Fin n)
  | .leaf i, _ => .leaf i
  | .node l r, x =>
    if x ∈ l.leaves then
      match l with
      | .leaf _ => r
      | .node _ _ => siblingSubtree l x
    else
      match r with
      | .leaf _ => l
      | .node _ _ => siblingSubtree r x

/-- The taxa of the first `j + 1` ranks under `σ`: `σ⁻¹(0), …, σ⁻¹(j)`. -/
def prefixTaxa {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) : Finset (Fin n) :=
  (Finset.univ.filter (fun k : Fin n => k.val ≤ j.val)).map σ.symm.toEmbedding

/-- The least `σ`-rank among the taxa of `T`: the step at which the first leaf below
`T` is adjoined. Returns `0` when `T` has no taxa (junk case). -/
def minRank {n : ℕ} (T : PlaneTree (Fin n)) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (((taxa T).image (fun x => (σ x).val)).sort (· ≤ ·))[0]?.getD 0

/-- The **OLA vector** of `T` under `σ` (Algorithm 1 of the source): coordinate `0`
is `0` and coordinate `1` is `1`; for `j ≥ 2`, adjoin `σ⁻¹(j)` to
`T|{ρ, σ⁻¹(0), …, σ⁻¹(j - 1)}` and record the label of the sibling `s_j` of
`σ⁻¹(j)`: the rank of `s_j` when it is a leaf, and `-(creation step)` of `s_j`
when it is an interior vertex. An interior vertex `.node l r` first appears once
both of its child subtrees contain an adjoined leaf, so its creation step is the
larger of the two children's least ranks, `max (minRank l σ) (minRank r σ)`.
Ranks are `0`-based here (`σ x : Fin n`), where the source uses `1`-based ranks, so each
label is the source's label moved one step toward zero (`σ(x) - 1` for a leaf, `-(i - 1)` for
an interior vertex): an injective relabelling, under which `olaDist` is the source's
`d^σ_OLA`. -/
def olaVector {n : ℕ} (T : PlaneTree (Fin n)) (σ : Equiv.Perm (Fin n)) : Fin n → ℤ :=
  fun j =>
    if j.val = 0 then 0
    else if j.val = 1 then 1
    else
      match restrict T (prefixTaxa σ j) with
      | none => 0
      | some R =>
        let sib := siblingSubtree R (σ.symm j)
        match sib with
        | .leaf x => ((σ x).val : ℤ)
        | .node l r => (-(max (minRank l σ) (minRank r σ) : ℤ))

/-- The **OLA distance** `d^σ_OLA(T, T')`: the Hamming distance between the OLA
vectors of `T` and `T'` under `σ`. -/
def olaDist {n : ℕ} (σ : Equiv.Perm (Fin n)) (T T' : PlaneTree (Fin n)) : ℕ :=
  hammingDist (olaVector T σ) (olaVector T' σ)

/-- The **OLA measure** `d*_OLA(T, T')`: the minimum of `d^σ_OLA(T, T')` over all
leaf orderings `σ`. -/
def olaMeasure {n : ℕ} (T T' : PlaneTree (Fin n)) : ℕ :=
  (Finset.univ.image (fun σ : Equiv.Perm (Fin n) => olaDist σ T T')).min'
    (Finset.image_nonempty.mpr (@Finset.univ_nonempty _ inferInstance ⟨1⟩))

/-- `T'` is obtained from `T` by one **rooted subtree prune and regraft**: for the
pruned clade `A` (a proper nonempty cluster of both `T` and `T'`), the pruned
subtree keeps its shape (`T|A = T'|A`) and the remaining trees agree
(`T|Aᶜ = T'|Aᶜ`), compared by their clusters. With `A` a cluster of both trees
and both restrictions agreeing, `T'` is exactly `T` with the subtree `A` pruned
and regrafted onto the component containing `ρ`. Both trees have the taxa `Fin n` as their
leaves, each exactly once. The same move is defined on the `ρ`-augmented tree by
`WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted.IsRSPRStep`. -/
def IsRSPRStep {n : ℕ} (T T' : PlaneTree (Fin n)) : Prop :=
  T.leaves = (Finset.univ : Finset (Fin n)).val ∧
    T'.leaves = (Finset.univ : Finset (Fin n)).val ∧
    ∃ A : Finset (Fin n), A.Nonempty ∧ A ≠ Finset.univ ∧ A ∈ clusters T ∧
      A ∈ clusters T' ∧
      (restrict T A).map clusters = (restrict T' A).map clusters ∧
      (restrict T Aᶜ).map clusters = (restrict T' Aᶜ).map clusters

/-- `T` is transformed into a tree with the clusters of `T'` by `k` rSPR moves. -/
def RSPRReachIn {n : ℕ} (k : ℕ) (T T' : PlaneTree (Fin n)) : Prop :=
  ∃ f : Fin (k + 1) → PlaneTree (Fin n),
    f 0 = T ∧ clusters (f (Fin.last k)) = clusters T' ∧
      ∀ i : Fin k, IsRSPRStep (f i.castSucc) (f i.succ)

/-- The **rSPR distance** `d_rSPR(T, T')`: the least number of rSPR moves transforming
`T` into `T'`. The same distance is defined on the `ρ`-augmented tree by
`WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted.rsprDist`, for which the
source's Theorem 1 is stated. -/
noncomputable def rsprDist {n : ℕ} (T T' : PlaneTree (Fin n)) : ℕ :=
  sInf {k | RSPRReachIn k T T'}

private theorem mem_taxa {n : ℕ} (t : PlaneTree (Fin n)) (x : Fin n) :
    x ∈ taxa t ↔ x ∈ t.leaves := by
  induction t with
  | leaf a => simp [taxa, PlaneTree.leaves]
  | node l r ihl ihr => simp [taxa, PlaneTree.leaves, ihl, ihr]

private theorem taxa_nonempty {n : ℕ} (t : PlaneTree (Fin n)) : (taxa t).Nonempty := by
  induction t with
  | leaf a => exact ⟨a, by simp [taxa]⟩
  | node l r ihl _ => exact ihl.mono Finset.subset_union_left

private theorem taxa_disjoint {n : ℕ} {l r : PlaneTree (Fin n)}
    (h : (PlaneTree.node l r).leaves.Nodup) : Disjoint (taxa l) (taxa r) := by
  rw [Finset.disjoint_left]
  intro x hl hr
  exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp h).2.2
    ((mem_taxa l x).mp hl) ((mem_taxa r x).mp hr)

private theorem root_cluster {n : ℕ} (t : PlaneTree (Fin n)) : taxa t ∈ clusters t := by
  cases t <;> simp [taxa, clusters]

private theorem cluster_subset {n : ℕ} {t : PlaneTree (Fin n)} {C : Finset (Fin n)}
    (h : C ∈ clusters t) : C ⊆ taxa t := by
  induction t with
  | leaf a =>
    have he : C = {a} := by simpa [clusters] using h
    exact he.le
  | node l r ihl ihr =>
    simp only [clusters, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · exact h.le
    · exact (ihl h).trans Finset.subset_union_left
    · exact (ihr h).trans Finset.subset_union_right

private theorem cluster_nonempty {n : ℕ} {t : PlaneTree (Fin n)} {C : Finset (Fin n)}
    (h : C ∈ clusters t) : C.Nonempty := by
  induction t with
  | leaf a =>
    have he : C = taxa (.leaf a) := by simpa [clusters, taxa] using h
    exact he.symm ▸ taxa_nonempty (.leaf a)
  | node l r ihl ihr =>
    simp only [clusters, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact taxa_nonempty (.node l r)
    · exact ihl h
    · exact ihr h

private theorem taxa_eq_of_clusters_eq {n : ℕ} {s t : PlaneTree (Fin n)}
    (h : clusters s = clusters t) : taxa s = taxa t :=
  Finset.Subset.antisymm (cluster_subset (h ▸ root_cluster s))
    (cluster_subset (h.symm ▸ root_cluster t))

private inductive Same {n : ℕ} : PlaneTree (Fin n) → PlaneTree (Fin n) → Prop
  | leaf (x : Fin n) : Same (.leaf x) (.leaf x)
  | node {l r l' r'} : Same l l' → Same r r' → Same (.node l r) (.node l' r')
  | swap {l r l' r'} : Same l l' → Same r r' → Same (.node l r) (.node r' l')

private theorem Same.refl {n : ℕ} (t : PlaneTree (Fin n)) : Same t t := by
  induction t with
  | leaf a => exact .leaf a
  | node _ _ hl hr => exact .node hl hr

private theorem Same.symm {n : ℕ} {s t : PlaneTree (Fin n)} (h : Same s t) : Same t s := by
  induction h with
  | leaf a => exact .leaf a
  | node _ _ hl hr => exact .node hl hr
  | swap _ _ hl hr => exact .swap hr hl

private theorem Same.leaves {n : ℕ} {s t : PlaneTree (Fin n)} (h : Same s t) :
    s.leaves = t.leaves := by
  induction h with
  | leaf => rfl
  | node _ _ hl hr => simp [PlaneTree.leaves, hl, hr]
  | swap _ _ hl hr => simp [PlaneTree.leaves, hl, hr, add_comm]

private theorem Same.taxa_eq {n : ℕ} {s t : PlaneTree (Fin n)} (h : Same s t) :
    taxa s = taxa t :=
  Finset.ext fun x => by rw [mem_taxa, mem_taxa, h.leaves]

private theorem Same.clusters_eq {n : ℕ} {s t : PlaneTree (Fin n)} (h : Same s t) :
    clusters s = clusters t := by
  induction h with
  | leaf => rfl
  | node hl hr ihl ihr => simp [clusters, hl.taxa_eq, hr.taxa_eq, ihl, ihr]
  | swap hl hr ihl ihr => simp [clusters, hl.taxa_eq, hr.taxa_eq, ihl, ihr, Finset.union_comm]

private theorem cluster_in_child {n : ℕ} {l r : PlaneTree (Fin n)}
    (h : (PlaneTree.node l r).leaves.Nodup) {C : Finset (Fin n)}
    (hC : C ∈ clusters (.node l r)) (hs : C ⊆ taxa l) : C ∈ clusters l := by
  obtain ⟨x, hx⟩ := cluster_nonempty hC
  have hd := Finset.disjoint_left.mp (taxa_disjoint h) (hs hx)
  simp only [clusters, Finset.mem_insert, Finset.mem_union] at hC
  rcases hC with rfl | hC | hC
  · obtain ⟨y, hy⟩ := taxa_nonempty r
    exact (Finset.disjoint_left.mp (taxa_disjoint h) (hs (Finset.mem_union_right _ hy)) hy).elim
  · exact hC
  · exact (hd (cluster_subset hC hx)).elim

private theorem child_clusters_eq {n : ℕ} {l r l' r' : PlaneTree (Fin n)}
    (h : (PlaneTree.node l r).leaves.Nodup) (h' : (PlaneTree.node l' r').leaves.Nodup)
    (hc : clusters (.node l r) = clusters (.node l' r')) (he : taxa l = taxa l') :
    clusters l = clusters l' := by
  ext C
  constructor <;> intro hC
  · exact cluster_in_child h' (hc ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ hC))
      (he ▸ cluster_subset hC)
  · exact cluster_in_child h (hc.symm ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ hC))
      (he.symm ▸ cluster_subset hC)

private theorem other_child_taxa {n : ℕ} {l r l' r' : PlaneTree (Fin n)}
    (h : (PlaneTree.node l r).leaves.Nodup) (h' : (PlaneTree.node l' r').leaves.Nodup)
    (hc : taxa (.node l r) = taxa (.node l' r')) (he : taxa l = taxa l') :
    taxa r = taxa r' := by
  have aux (a b : Finset (Fin n)) (hd : Disjoint a b) : (a ∪ b) \ a = b := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hm, hn⟩ => hm.resolve_left hn,
      fun hb => ⟨.inr hb, fun ha => Finset.disjoint_left.mp hd ha hb⟩⟩
  rw [← aux _ _ (taxa_disjoint h), ← aux _ _ (taxa_disjoint h'), he]
  change taxa l ∪ taxa r = taxa l' ∪ taxa r' at hc
  rw [he] at hc
  exact congrArg (· \ taxa l') hc

private theorem same_of_clusters_eq {n : ℕ} {s t : PlaneTree (Fin n)}
    (hs : s.leaves.Nodup) (ht : t.leaves.Nodup) (hc : clusters s = clusters t) :
    Same s t := by
  induction s generalizing t with
  | leaf a =>
    have h := taxa_eq_of_clusters_eq hc
    cases t with
    | leaf b =>
      have hab : a = b := by simpa [taxa] using h
      subst b
      exact .leaf a
    | node l r =>
      obtain ⟨x, hx⟩ := taxa_nonempty l
      obtain ⟨y, hy⟩ := taxa_nonempty r
      have hx' : x = a := by
        have : x ∈ taxa (.leaf a) := h.symm ▸ Finset.mem_union_left (taxa r) hx
        simpa [taxa] using this
      have hy' : y = a := by
        have : y ∈ taxa (.leaf a) := h.symm ▸ Finset.mem_union_right (taxa l) hy
        simpa [taxa] using this
      exact (Finset.disjoint_left.mp (taxa_disjoint ht) hx (hx'.trans hy'.symm ▸ hy)).elim
  | node l r ihl ihr =>
    cases t with
    | leaf a =>
      have h := taxa_eq_of_clusters_eq hc
      obtain ⟨x, hx⟩ := taxa_nonempty l
      obtain ⟨y, hy⟩ := taxa_nonempty r
      have hx' : x = a := by
        have : x ∈ taxa (.leaf a) := h ▸ Finset.mem_union_left (taxa r) hx
        simpa [taxa] using this
      have hy' : y = a := by
        have : y ∈ taxa (.leaf a) := h ▸ Finset.mem_union_right (taxa l) hy
        simpa [taxa] using this
      exact (Finset.disjoint_left.mp (taxa_disjoint hs) hx (hx'.trans hy'.symm ▸ hy)).elim
    | node l' r' =>
      have htl : taxa l ∈ clusters (.node l' r') :=
        hc ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ (root_cluster l))
      have hlt : taxa l' ∈ clusters (.node l r) :=
        hc.symm ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ (root_cluster l'))
      have hrt : taxa r' ∈ clusters (.node l r) :=
        hc.symm ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ (root_cluster r'))
      have hproper {a b : PlaneTree (Fin n)} (hn : (PlaneTree.node a b).leaves.Nodup) :
          taxa a ≠ taxa (.node a b) := by
        obtain ⟨x, hx⟩ := taxa_nonempty b
        intro he
        exact Finset.disjoint_left.mp (taxa_disjoint hn)
          (he.symm ▸ Finset.mem_union_right _ hx) hx
      have hproperRight {a b : PlaneTree (Fin n)} (hn : (PlaneTree.node a b).leaves.Nodup) :
          taxa b ≠ taxa (.node a b) := by
        have := hproper (a := b) (b := a) (by simpa [PlaneTree.leaves, add_comm] using hn)
        simpa [taxa, Finset.union_comm] using this
      have swap_eq (a b : PlaneTree (Fin n)) :
          clusters (.node a b) = clusters (.node b a) := by
        simp [clusters, Finset.union_comm]
      have align {a b : PlaneTree (Fin n)} (hab : (PlaneTree.node a b).leaves.Nodup)
          (he : clusters (.node l r) = clusters (.node a b))
          (hal : taxa a ∈ clusters (.node l r)) (hsub : taxa l ⊆ taxa a) :
          Same l a ∧ Same r b := by
        have hla : taxa l = taxa a := by
          obtain ⟨x, hx⟩ := taxa_nonempty l
          simp only [clusters, Finset.mem_insert, Finset.mem_union] at hal
          rcases hal with hall | hall | hall
          · exact (hproper hab (hall.trans (taxa_eq_of_clusters_eq he))).elim
          · exact Finset.Subset.antisymm hsub (cluster_subset hall)
          · exact (Finset.disjoint_left.mp (taxa_disjoint hs) hx
              (cluster_subset hall (hsub hx))).elim
        have hrb := other_child_taxa hs hab (taxa_eq_of_clusters_eq he) hla
        have hls := Multiset.nodup_add.mp hs
        have hrs := Multiset.nodup_add.mp hab
        refine ⟨ihl hls.1 hrs.1 (child_clusters_eq hs hab he hla), ?_⟩
        apply ihr hls.2.1 hrs.2.1
        exact child_clusters_eq
          (by simpa [PlaneTree.leaves, add_comm] using hs)
          (by simpa [PlaneTree.leaves, add_comm] using hab)
          ((swap_eq l r).symm.trans (he.trans (swap_eq a b))) hrb
      simp only [clusters, Finset.mem_insert, Finset.mem_union] at htl
      rcases htl with he | hl | hr
      · exact (hproper hs (he.trans (taxa_eq_of_clusters_eq hc).symm)).elim
      · obtain ⟨hl, hr⟩ := align ht hc hlt (cluster_subset hl)
        exact .node hl hr
      · have hs' : (PlaneTree.node r' l').leaves.Nodup := by
          simpa [PlaneTree.leaves, add_comm] using ht
        obtain ⟨hl, hr⟩ := align hs' (hc.trans (swap_eq l' r')) hrt (cluster_subset hr)
        exact .swap hl hr

private def joinRestricted {n : ℕ} :
    Option (PlaneTree (Fin n)) → Option (PlaneTree (Fin n)) → Option (PlaneTree (Fin n))
  | some l, some r => some (.node l r)
  | some l, none => some l
  | none, some r => some r
  | none, none => none

private theorem restrict_node {n : ℕ} (l r : PlaneTree (Fin n)) (S : Finset (Fin n)) :
    restrict (.node l r) S = joinRestricted (restrict l S) (restrict r S) := rfl

private theorem restrict_taxa {n : ℕ} (t : PlaneTree (Fin n)) (S : Finset (Fin n)) :
    (restrict t S).elim ∅ taxa = taxa t ∩ S := by
  induction t with
  | leaf a =>
    ext x
    by_cases ha : a ∈ S <;> simp [restrict, taxa, ha]
  | node l r ihl ihr =>
    rw [restrict_node, taxa, Finset.union_inter_distrib_right, ← ihl, ← ihr]
    cases restrict l S <;> cases restrict r S <;> simp [joinRestricted, taxa]

private theorem restrict_some_taxa {n : ℕ} {t u : PlaneTree (Fin n)} {S : Finset (Fin n)}
    (h : restrict t S = some u) : taxa u = taxa t ∩ S := by
  simpa [h] using restrict_taxa t S

private theorem restrict_none_iff {n : ℕ} {t : PlaneTree (Fin n)} {S : Finset (Fin n)} :
    restrict t S = none ↔ Disjoint (taxa t) S := by
  have he := restrict_taxa t S
  cases hh : restrict t S with
  | none => simp [hh] at he; simp [Finset.disjoint_iff_inter_eq_empty, ← he]
  | some u =>
    simp only [hh, Option.elim] at he
    simp [Finset.disjoint_iff_inter_eq_empty, ← he, (taxa_nonempty u).ne_empty]

private theorem restrict_all {n : ℕ} {t : PlaneTree (Fin n)} {S : Finset (Fin n)}
    (h : taxa t ⊆ S) : restrict t S = some t := by
  induction t with
  | leaf a => simp [restrict, h (by simp [taxa] : a ∈ taxa (.leaf a))]
  | node l r ihl ihr =>
    simp [restrict_node, ihl (Finset.subset_union_left.trans h),
      ihr (Finset.subset_union_right.trans h), joinRestricted]

private theorem restrict_nodup {n : ℕ} {t u : PlaneTree (Fin n)} {S : Finset (Fin n)}
    (hn : t.leaves.Nodup) (h : restrict t S = some u) : u.leaves.Nodup := by
  induction t generalizing u with
  | leaf a =>
    by_cases ha : a ∈ S
    · rw [restrict, ite_eq_left ha] at h
      exact Option.some.inj h ▸ hn
    · simp [restrict, ha] at h
  | node l r ihl ihr =>
    obtain ⟨hl, hr, hd⟩ := Multiset.nodup_add.mp hn
    rw [restrict_node] at h
    cases hL : restrict l S with
    | none =>
      cases hR : restrict r S with
      | none => simp [hL, hR, joinRestricted] at h
      | some r' =>
        simp only [hL, hR, joinRestricted, Option.some.injEq] at h
        subst u
        exact ihr hr hR
    | some l' =>
      cases hR : restrict r S with
      | none =>
        simp only [hL, hR, joinRestricted, Option.some.injEq] at h
        subst u
        exact ihl hl hL
      | some r' =>
        simp only [hL, hR, joinRestricted, Option.some.injEq] at h
        subst u
        refine Multiset.nodup_add.mpr ⟨ihl hl hL, ihr hr hR, Multiset.disjoint_left.mpr ?_⟩
        intro x hx hy
        have mem_left : x ∈ taxa l := Finset.mem_of_mem_inter_left
          (restrict_some_taxa hL ▸ (mem_taxa l' x).2 hx)
        have mem_right : x ∈ taxa r := Finset.mem_of_mem_inter_left
          (restrict_some_taxa hR ▸ (mem_taxa r' x).2 hy)
        exact Multiset.disjoint_left.mp hd ((mem_taxa l x).1 mem_left)
          ((mem_taxa r x).1 mem_right)

private inductive SameOption {n : ℕ} :
    Option (PlaneTree (Fin n)) → Option (PlaneTree (Fin n)) → Prop
  | none : SameOption none none
  | some {s t} : Same s t → SameOption (some s) (some t)

private theorem SameOption.join {n : ℕ} {a b c d : Option (PlaneTree (Fin n))}
    (h : SameOption a b) (h' : SameOption c d) :
    SameOption (joinRestricted a c) (joinRestricted b d) := by
  cases h <;> cases h'
  · exact .none
  · exact .some ‹Same _ _›
  · exact .some ‹Same _ _›
  · exact .some (.node ‹Same _ _› ‹Same _ _›)

private theorem SameOption.join_swap {n : ℕ} {a b c d : Option (PlaneTree (Fin n))}
    (h : SameOption a b) (h' : SameOption c d) :
    SameOption (joinRestricted a c) (joinRestricted d b) := by
  cases h <;> cases h'
  · exact .none
  · exact .some ‹Same _ _›
  · exact .some ‹Same _ _›
  · exact .some (.swap ‹Same _ _› ‹Same _ _›)

private theorem Same.restrict_same {n : ℕ} {t u : PlaneTree (Fin n)} (h : Same t u)
    (S : Finset (Fin n)) : SameOption (restrict t S) (restrict u S) := by
  induction h with
  | leaf a =>
    by_cases ha : a ∈ S
    · simpa [restrict, ha] using SameOption.some (Same.leaf a)
    · simp only [restrict, ha, ite_false]
      exact .none
  | node _ _ ihl ihr => exact ihl.join ihr
  | swap _ _ ihl ihr => exact ihl.join_swap ihr

private theorem same_restrict_of_eq {n : ℕ} {t u s v : PlaneTree (Fin n)}
    {S : Finset (Fin n)} (ht : t.leaves.Nodup) (hu : u.leaves.Nodup)
    (hs : restrict t S = some s) (hv : restrict u S = some v)
    (he : (restrict t S).map clusters = (restrict u S).map clusters) : Same s v := by
  apply same_of_clusters_eq (restrict_nodup ht hs) (restrict_nodup hu hv)
  simpa [hs, hv] using he

private theorem sibling_node {n : ℕ} (l r : PlaneTree (Fin n)) (x : Fin n) :
    siblingSubtree (.node l r) x =
      if x ∈ l.leaves then
        match l with
        | .leaf _ => r
        | .node _ _ => siblingSubtree l x
      else
        match r with
        | .leaf _ => l
        | .node _ _ => siblingSubtree r x := by
  cases l <;> cases r <;> rfl

private theorem Same.sibling {n : ℕ} {s t : PlaneTree (Fin n)} (h : Same s t)
    (hn : s.leaves.Nodup) {x : Fin n} (hx : x ∈ s.leaves) :
    Same (siblingSubtree s x) (siblingSubtree t x) := by
  induction h with
  | leaf a => exact .leaf a
  | @node l r l' r' hl hr ihl ihr =>
    obtain ⟨hnl, hnr, _⟩ := Multiset.nodup_add.mp hn
    by_cases hx' : x ∈ l.leaves
    · rw [sibling_node, sibling_node, ← hl.leaves, ite_eq_left hx', ite_eq_left hx']
      cases hl
      · exact hr
      · exact ihl hnl hx'
      · exact ihl hnl hx'
    · have hxr := (Multiset.mem_add.mp hx).resolve_left hx'
      rw [sibling_node, sibling_node, ← hl.leaves, ite_eq_right hx', ite_eq_right hx']
      cases hr
      · exact hl
      · exact ihr hnr hxr
      · exact ihr hnr hxr
  | @swap l r l' r' hl hr ihl ihr =>
    obtain ⟨hnl, hnr, hd⟩ := Multiset.nodup_add.mp hn
    by_cases hxl : x ∈ l.leaves
    · have hxr := Multiset.disjoint_left.mp hd hxl
      rw [sibling_node, sibling_node, ← hr.leaves, ite_eq_left hxl, ite_eq_right hxr]
      cases hl
      · exact hr
      · exact ihl hnl hxl
      · exact ihl hnl hxl
    · have hxr := (Multiset.mem_add.mp hx).resolve_left hxl
      rw [sibling_node, sibling_node, ← hr.leaves, ite_eq_right hxl, ite_eq_left hxr]
      cases hr
      · exact hl
      · exact ihr hnr hxr
      · exact ihr hnr hxr

-- Tagging internal vertices lets us count the child pairs changed by each move.
private inductive IndexedTree (n : ℕ) where
  | leaf : Fin n → IndexedTree n
  | node : ℕ → IndexedTree n → IndexedTree n → IndexedTree n

private abbrev Vertex (n : ℕ) := Fin n ⊕ ℕ

private abbrev ChildPair (n : ℕ) := ℕ × Finset (Vertex n)

private def IndexedTree.erase {n : ℕ} : IndexedTree n → PlaneTree (Fin n)
  | .leaf x => .leaf x
  | .node _ l r => .node l.erase r.erase

private def IndexedTree.root {n : ℕ} : IndexedTree n → Vertex n
  | .leaf x => .inl x
  | .node a _ _ => .inr a

private def IndexedTree.vertices {n : ℕ} : IndexedTree n → Multiset (Vertex n)
  | .leaf x => {Sum.inl x}
  | .node a l r => {Sum.inr a} + (l.vertices + r.vertices)

private def IndexedTree.pairs {n : ℕ} : IndexedTree n → Finset (ChildPair n)
  | .leaf _ => ∅
  | .node a l r => insert (a, {l.root, r.root}) (l.pairs ∪ r.pairs)

private theorem IndexedTree.root_mem {n : ℕ} (t : IndexedTree n) :
    t.root ∈ t.vertices := by
  cases t <;> simp [root, vertices]

private theorem IndexedTree.nodup_node {n : ℕ} {a : ℕ} {l r : IndexedTree n}
    (h : (IndexedTree.node a l r).vertices.Nodup) :
    l.vertices.Nodup ∧ r.vertices.Nodup ∧ Disjoint l.vertices r.vertices :=
  Multiset.nodup_add.mp (Multiset.nodup_add.mp h).2.1

private theorem IndexedTree.root_ne {n : ℕ} {a : ℕ} {l r : IndexedTree n}
    (h : (IndexedTree.node a l r).vertices.Nodup) : l.root ≠ r.root := by
  intro he
  exact Multiset.disjoint_left.mp (nodup_node h).2.2 l.root_mem (he.symm ▸ r.root_mem)

private theorem IndexedTree.index_exists {n : ℕ} (t : PlaneTree (Fin n))
    (ht : t.leaves.Nodup) (lo : ℕ) :
    ∃ s : IndexedTree n, s.erase = t ∧ s.vertices.Nodup ∧
      ∃ hi : ℕ, lo ≤ hi ∧
        (∀ a : ℕ, Sum.inr a ∈ s.vertices → lo ≤ a ∧ a < hi) ∧
        ∀ x : Fin n, Sum.inl x ∈ s.vertices ↔ x ∈ t.leaves := by
  induction t generalizing lo with
  | leaf a =>
    exact ⟨.leaf a, rfl, by simp [vertices], lo, le_rfl, by simp [vertices],
      by simp [vertices, PlaneTree.leaves]⟩
  | node l r ihl ihr =>
    obtain ⟨hl, hr, hd⟩ := Multiset.nodup_add.mp ht
    obtain ⟨l', rfl, hln, mid, hm, hlo, hlt⟩ := ihl hl (lo + 1)
    obtain ⟨r', rfl, hrn, hi, hh, hro, hrt⟩ := ihr hr mid
    have hnotl : Sum.inr lo ∉ l'.vertices := fun h => by have := (hlo lo h).1; omega
    have hnotr : Sum.inr lo ∉ r'.vertices := fun h => by have := (hro lo h).1; omega
    refine ⟨.node lo l' r', rfl, ?_, hi, by omega, ?_, ?_⟩
    · refine Multiset.nodup_add.mpr ⟨by simp, Multiset.nodup_add.mpr ⟨hln, hrn, ?_⟩, ?_⟩
      · apply Multiset.disjoint_left.mpr
        intro x hx hy
        cases x with
        | inl x => exact Multiset.disjoint_left.mp hd ((hlt x).1 hx) ((hrt x).1 hy)
        | inr a => exact (not_lt_of_ge (hro a hy).1) (hlo a hx).2
      · apply Multiset.disjoint_left.mpr
        intro x hx hh
        rw [Multiset.mem_singleton] at hx
        subst x
        exact (Multiset.mem_add.mp hh).elim hnotl hnotr
    · intro a ha
      simp only [vertices, Multiset.mem_add, Multiset.mem_singleton, Sum.inr.injEq] at ha
      rcases ha with rfl | hl | hr
      · omega
      · have := hlo a hl
        omega
      · have := hro a hr
        omega
    · intro x
      simp [vertices, PlaneTree.leaves, Multiset.mem_add, hlt, hrt]

private theorem IndexedTree.align {n : ℕ} {s : IndexedTree n} {t : PlaneTree (Fin n)}
    (h : Same s.erase t) :
    ∃ u : IndexedTree n, u.erase = t ∧ u.root = s.root ∧
      u.vertices = s.vertices ∧ u.pairs = s.pairs := by
  induction s generalizing t with
  | leaf x =>
    cases h
    exact ⟨.leaf x, rfl, rfl, rfl, rfl⟩
  | node a l r ihl ihr =>
    change Same (.node l.erase r.erase) t at h
    cases h with
    | node hl hr =>
      obtain ⟨l', rfl, hlr, hlv, hlp⟩ := ihl hl
      obtain ⟨r', rfl, hrr, hrv, hrp⟩ := ihr hr
      exact ⟨.node a l' r', rfl, rfl, by simp [vertices, hlv, hrv],
        by simp [pairs, hlr, hrr, hlp, hrp]⟩
    | swap hl hr =>
      obtain ⟨l', rfl, hlr, hlv, hlp⟩ := ihl hl
      obtain ⟨r', rfl, hrr, hrv, hrp⟩ := ihr hr
      exact ⟨.node a r' l', rfl, rfl, by simp [vertices, hlv, hrv, add_comm],
        by simp [pairs, hlr, hrr, hlp, hrp, Finset.pair_comm, Finset.union_comm]⟩

private inductive Context (n : ℕ) where
  | hole : Context n
  | left : ℕ → Context n → IndexedTree n → Context n
  | right : ℕ → IndexedTree n → Context n → Context n

private def Context.plug {n : ℕ} : Context n → IndexedTree n → IndexedTree n
  | .hole, t => t
  | .left a c r, t => .node a (c.plug t) r
  | .right a l c, t => .node a l (c.plug t)

private theorem Context.vertices {n : ℕ} (c : Context n) (s t : IndexedTree n) :
    (c.plug s).vertices + t.vertices = (c.plug t).vertices + s.vertices := by
  induction c with
  | hole => exact add_comm _ _
  | left a c r ih =>
    simpa only [plug, IndexedTree.vertices, add_assoc, add_left_comm, add_comm]
      using congrArg (fun x => {Sum.inr a} + r.vertices + x) ih
  | right a l c ih =>
    simpa only [plug, IndexedTree.vertices, add_assoc, add_left_comm, add_comm]
      using congrArg (fun x => {Sum.inr a} + l.vertices + x) ih

private theorem Context.pairs_mono {n : ℕ} (c : Context n) (s : IndexedTree n) :
    s.pairs ⊆ (c.plug s).pairs := by
  induction c with
  | hole => exact le_rfl
  | left a c r ih =>
    exact ih.trans (fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
  | right a l c ih =>
    exact ih.trans (fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))

private theorem IndexedTree.pairs_extend_left {n : ℕ} {s t r : IndexedTree n}
    {D : Finset (ChildPair n)} (a : ℕ) (hr : s.root = t.root)
    (h : s.pairs ⊆ t.pairs ∪ D) :
    (IndexedTree.node a s r).pairs ⊆ (IndexedTree.node a t r).pairs ∪ D := by
  intro x hx
  simp only [pairs, hr, Finset.mem_insert, Finset.mem_union] at hx ⊢
  rcases hx with he | hs | hr
  · exact .inl (.inl he)
  · exact (Finset.mem_union.mp (h hs)).elim (fun ht => .inl (.inr (.inl ht))) Or.inr
  · exact .inl (.inr (.inr hr))

private theorem IndexedTree.pairs_swap {n : ℕ} (a : ℕ) (s t : IndexedTree n) :
    (IndexedTree.node a s t).pairs = (IndexedTree.node a t s).pairs := by
  simp [pairs, Finset.pair_comm, Finset.union_comm]

private theorem Context.pairs_change {n : ℕ} (c : Context n) (s t : IndexedTree n) :
    ∃ D : Finset (ChildPair n), D.card ≤ 1 ∧
      (c.plug s).pairs ⊆ (c.plug t).pairs ∪ (s.pairs ∪ D) := by
  induction c with
  | hole =>
    exact ⟨∅, by simp, fun _ h => Finset.mem_union_right _ (Finset.mem_union_left _ h)⟩
  | left a c r ih =>
    cases c with
    | hole =>
      refine ⟨{(a, {s.root, r.root})}, by simp, ?_⟩
      intro x hx
      simp only [plug, IndexedTree.pairs, Finset.mem_insert, Finset.mem_union,
        Finset.mem_singleton] at hx ⊢
      rcases hx with he | hs | hr
      · exact .inr (.inr he)
      · exact .inr (.inl hs)
      · exact .inl (.inr (.inr hr))
    | left b c u =>
      obtain ⟨D, hD, hsub⟩ := ih
      exact ⟨D, hD, IndexedTree.pairs_extend_left a rfl hsub⟩
    | right b u c =>
      obtain ⟨D, hD, hsub⟩ := ih
      exact ⟨D, hD, IndexedTree.pairs_extend_left a rfl hsub⟩
  | right a l c ih =>
    change ∃ D : Finset (ChildPair n), D.card ≤ 1 ∧
      (IndexedTree.node a l (c.plug s)).pairs ⊆
        (IndexedTree.node a l (c.plug t)).pairs ∪ (s.pairs ∪ D)
    rw [IndexedTree.pairs_swap a l (c.plug s), IndexedTree.pairs_swap a l (c.plug t)]
    cases c with
    | hole =>
      refine ⟨{(a, {s.root, l.root})}, by simp, ?_⟩
      intro x hx
      simp only [plug, IndexedTree.pairs, Finset.mem_insert, Finset.mem_union,
        Finset.mem_singleton] at hx ⊢
      rcases hx with he | hs | hl
      · exact .inr (.inr he)
      · exact .inr (.inl hs)
      · exact .inl (.inr (.inr hl))
    | left b c u =>
      obtain ⟨D, hD, hsub⟩ := ih
      exact ⟨D, hD, IndexedTree.pairs_extend_left a rfl hsub⟩
    | right b u c =>
      obtain ⟨D, hD, hsub⟩ := ih
      exact ⟨D, hD, IndexedTree.pairs_extend_left a rfl hsub⟩

private theorem Context.taxa_subset {n : ℕ} (c : Context n) (s : IndexedTree n) :
    taxa s.erase ⊆ taxa (c.plug s).erase := by
  induction c with
  | hole => exact le_rfl
  | left a c r ih => exact ih.trans Finset.subset_union_left
  | right a l c ih => exact ih.trans Finset.subset_union_right

private theorem Context.restrict_piece {n : ℕ} (c : Context n) (s : IndexedTree n)
    (h : (c.plug s).erase.leaves.Nodup) :
    restrict (c.plug s).erase (taxa s.erase) = some s.erase := by
  induction c with
  | hole => exact restrict_all le_rfl
  | left a c r ih =>
    have hr : restrict r.erase (taxa s.erase) = none :=
      restrict_none_iff.mpr ((taxa_disjoint h).symm.mono_right (c.taxa_subset s))
    change restrict (.node (c.plug s).erase r.erase) _ = _
    rw [restrict_node, ih (Multiset.nodup_add.mp h).1, hr]
    rfl
  | right a l c ih =>
    have hl : restrict l.erase (taxa s.erase) = none :=
      restrict_none_iff.mpr ((taxa_disjoint h).mono_right (c.taxa_subset s))
    change restrict (.node l.erase (c.plug s).erase) _ = _
    rw [restrict_node, hl, ih (Multiset.nodup_add.mp h).2.1]
    rfl

private theorem Context.restrict_compl {n : ℕ} (c : Context n) (s t : IndexedTree n)
    {A : Finset (Fin n)} (h : (c.plug s).erase.leaves.Nodup) (hA : A ⊆ taxa s.erase)
    (hr : restrict s.erase Aᶜ = some t.erase) :
    restrict (c.plug s).erase Aᶜ = some (c.plug t).erase := by
  induction c with
  | hole => exact hr
  | left a c r ih =>
    have hd := (taxa_disjoint h).symm.mono_right (hA.trans (c.taxa_subset s))
    have hall : taxa r.erase ⊆ Aᶜ := fun _ hx =>
      Finset.mem_compl.mpr (Finset.disjoint_left.mp hd hx)
    change restrict (.node (c.plug s).erase r.erase) Aᶜ =
      some (.node (c.plug t).erase r.erase)
    rw [restrict_node, ih (Multiset.nodup_add.mp h).1, restrict_all hall]
    rfl
  | right a l c ih =>
    have hd := (taxa_disjoint h).mono_right (hA.trans (c.taxa_subset s))
    have hall : taxa l.erase ⊆ Aᶜ := fun _ hx =>
      Finset.mem_compl.mpr (Finset.disjoint_left.mp hd hx)
    change restrict (.node l.erase (c.plug s).erase) Aᶜ =
      some (.node l.erase (c.plug t).erase)
    rw [restrict_node, restrict_all hall, ih (Multiset.nodup_add.mp h).2.1]
    rfl

private def fork {n : ℕ} (left : Bool) (a : ℕ) (s b : IndexedTree n) : IndexedTree n :=
  if left then .node a s b else .node a b s

private theorem fork_vertices {n : ℕ} (left : Bool) (a : ℕ) (s b : IndexedTree n) :
    (fork left a s b).vertices = b.vertices + ({Sum.inr a} + s.vertices) := by
  cases left
  · simp only [fork, Bool.false_eq_true, ite_false, IndexedTree.vertices]
    ac_rfl
  · simp only [fork, ite_true, IndexedTree.vertices]
    ac_rfl

private theorem fork_pairs {n : ℕ} (left : Bool) (a : ℕ) (s b : IndexedTree n) :
    (fork left a s b).pairs = insert (a, {s.root, b.root}) (s.pairs ∪ b.pairs) := by
  cases left
  · exact IndexedTree.pairs_swap a b s
  · rfl

private theorem Context.split {n : ℕ} (c : Context n) (h : c ≠ .hole) :
    ∃ (d : Context n) (left : Bool) (a : ℕ) (b : IndexedTree n),
      ∀ s, c.plug s = d.plug (fork left a s b) := by
  classical
  induction c with
  | hole => exact (h rfl).elim
  | left a c r ih =>
    by_cases hc : c = .hole
    · subst c
      exact ⟨.hole, true, a, r, fun _ => rfl⟩
    · obtain ⟨d, left, b, u, hd⟩ := ih hc
      exact ⟨.left a d r, left, b, u, fun s => congrArg (fun t => IndexedTree.node a t r) (hd s)⟩
  | right a l c ih =>
    by_cases hc : c = .hole
    · subst c
      exact ⟨.hole, false, a, l, fun _ => rfl⟩
    · obtain ⟨d, left, b, u, hd⟩ := ih hc
      exact ⟨.right a l d, left, b, u, fun s => congrArg (IndexedTree.node a l) (hd s)⟩

private theorem IndexedTree.has_clade {n : ℕ} (t : IndexedTree n) {A : Finset (Fin n)}
    (h : A ∈ clusters t.erase) :
    ∃ c : Context n, ∃ s : IndexedTree n, t = c.plug s ∧ taxa s.erase = A := by
  induction t with
  | leaf x =>
    exact ⟨.hole, .leaf x, rfl, by simpa [erase, taxa, clusters, eq_comm] using h⟩
  | node a l r ihl ihr =>
    simp only [erase, clusters, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · exact ⟨.hole, .node a l r, rfl, h.symm⟩
    · obtain ⟨c, s, hs, hA⟩ := ihl h
      exact ⟨.left a c r, s, congrArg (fun t => IndexedTree.node a t r) hs, hA⟩
    · obtain ⟨c, s, hs, hA⟩ := ihr h
      exact ⟨.right a l c, s, congrArg (IndexedTree.node a l) hs, hA⟩

private theorem IndexedTree.full_taxa {n : ℕ} {t : PlaneTree (Fin n)}
    (h : t.leaves = (Finset.univ : Finset (Fin n)).val) : taxa t = Finset.univ := by
  ext x
  simp [mem_taxa, h]

private theorem Context.erase_nodup_inside {n : ℕ} (c : Context n) (s : IndexedTree n)
    (h : (c.plug s).erase.leaves.Nodup) : s.erase.leaves.Nodup := by
  induction c with
  | hole => exact h
  | left a c r ih => exact ih (Multiset.nodup_add.mp h).1
  | right a l c ih => exact ih (Multiset.nodup_add.mp h).2.1

private theorem IndexedTree.decompose {n : ℕ} (t : IndexedTree n) {A : Finset (Fin n)}
    (ht : t.erase.leaves.Nodup) (h : A ∈ clusters t.erase) (hA : A ≠ taxa t.erase) :
    ∃ c : Context n, ∃ s b : IndexedTree n, ∃ left a,
      t = c.plug (fork left a s b) ∧
      restrict t.erase A = some s.erase ∧ restrict t.erase Aᶜ = some (c.plug b).erase := by
  obtain ⟨c, s, hcs, hcA⟩ := t.has_clade h
  have hc : c ≠ .hole := by
    intro he
    subst c
    exact hA (hcA.symm.trans (congrArg (taxa ∘ IndexedTree.erase) hcs).symm)
  obtain ⟨d, left, a, b, hd⟩ := c.split hc
  refine ⟨d, s, b, left, a, hcs.trans (hd s), ?_, ?_⟩
  · rw [← hcA, hcs]
    exact c.restrict_piece s (hcs ▸ ht)
  · rw [hcs.trans (hd s)] at ht ⊢
    have hnode := d.erase_nodup_inside _ ht
    have hdj : Disjoint (taxa s.erase) (taxa b.erase) := by
      cases left
      · exact (taxa_disjoint hnode).symm
      · exact taxa_disjoint hnode
    have hnone : restrict s.erase Aᶜ = none :=
      restrict_none_iff.mpr (Finset.disjoint_left.mpr fun _ hx hxc =>
        Finset.mem_compl.mp hxc (hcA ▸ hx))
    have hall : restrict b.erase Aᶜ = some b.erase := restrict_all fun x hx =>
      Finset.mem_compl.mpr fun hm => Finset.disjoint_left.mp hdj (hcA.symm ▸ hm) hx
    apply d.restrict_compl _ _ ht
    · cases left
      · exact hcA ▸ Finset.subset_union_right
      · exact hcA ▸ Finset.subset_union_left
    · cases left <;> simp [fork, erase, restrict_node, hnone, hall, joinRestricted]

private theorem Context.align {n : ℕ} (c : Context n) (b v : IndexedTree n)
    (h : v.erase = (c.plug b).erase) :
    ∃ d : Context n, ∃ u : IndexedTree n, d.plug u = v ∧ u.erase = b.erase ∧
      ∀ s t : IndexedTree n, s.erase = t.erase → (d.plug s).erase = (c.plug t).erase := by
  induction c generalizing v with
  | hole => exact ⟨.hole, v, rfl, h, fun _ _ h => h⟩
  | left a c r ih =>
    cases v with
    | leaf x => simp [plug, IndexedTree.erase] at h
    | node a' l' r' =>
      simp only [plug, IndexedTree.erase, PlaneTree.node.injEq] at h
      obtain ⟨d, u, hu, hb, hd⟩ := ih l' h.1
      exact ⟨.left a' d r', u, congrArg (fun t => IndexedTree.node a' t r') hu, hb,
        fun s t he => congrArg₂ PlaneTree.node (hd s t he) h.2⟩
  | right a l c ih =>
    cases v with
    | leaf x => simp [plug, IndexedTree.erase] at h
    | node a' l' r' =>
      simp only [plug, IndexedTree.erase, PlaneTree.node.injEq] at h
      obtain ⟨d, u, hu, hb, hd⟩ := ih r' h.2
      exact ⟨.right a' l' d, u, congrArg (IndexedTree.node a' l') hu, hb,
        fun s t he => congrArg₂ PlaneTree.node h.1 (hd s t he)⟩

private theorem IndexedTree.follow_step {n : ℕ} (t : IndexedTree n) (T : PlaneTree (Fin n))
    (hn : t.vertices.Nodup) (h : IsRSPRStep t.erase T) :
    ∃ u : IndexedTree n, u.erase = T ∧ u.vertices.Nodup ∧
      ∃ D : Finset (ChildPair n), D.card ≤ 3 ∧ t.pairs ⊆ u.pairs ∪ D := by
  obtain ⟨ht, hT, A, _, hA, hAt, hAT, hs, hb⟩ := h
  have htn : t.erase.leaves.Nodup := ht.symm ▸ Finset.univ.nodup
  have hTn : T.leaves.Nodup := hT.symm ▸ Finset.univ.nodup
  obtain ⟨v, hv, _, _⟩ := index_exists T hTn 0
  obtain ⟨c, s, b, left, a, htcb, hsr, hbr⟩ :=
    t.decompose htn hAt (full_taxa ht ▸ hA)
  obtain ⟨e, s', b', left', a', hveb, hs'r, hb'r⟩ :=
    v.decompose (hv.symm ▸ hTn) (hv.symm ▸ hAT)
      (full_taxa (hv ▸ hT) ▸ hA)
  rw [hv] at hs'r hb'r
  obtain ⟨s₁, hse, _, hsv, hsp⟩ := align (same_restrict_of_eq htn hTn hsr hs'r hs)
  obtain ⟨q, hqe, _, hqv, hqp⟩ := align (same_restrict_of_eq htn hTn hbr hb'r hb)
  obtain ⟨d, b₁, hd, hbe, he⟩ := e.align b' q hqe
  let u := d.plug (fork left' a s₁ b₁)
  have hue : u.erase = T := by
    have hef : (fork left' a s₁ b₁).erase = (fork left' a' s' b').erase := by
      cases left' <;> simp [fork, erase, hse, hbe]
    exact (he _ _ hef).trans ((congrArg erase hveb).symm.trans hv)
  have hvc (e : Context n) (f : Bool) (s b : IndexedTree n) :
      (e.plug (fork f a s b)).vertices = (e.plug b).vertices + ({Sum.inr a} + s.vertices) := by
    apply add_right_cancel (b := b.vertices)
    have he := e.vertices (fork f a s b) b
    rw [fork_vertices] at he
    simpa only [add_assoc, add_left_comm, add_comm] using he
  have huv : u.vertices = t.vertices := by
    change (d.plug (fork left' a s₁ b₁)).vertices = t.vertices
    conv_rhs => rw [htcb, hvc]
    rw [hvc, hd, hqv, hsv]
  obtain ⟨D₁, hD₁, hcut⟩ := c.pairs_change (fork left a s b) b
  obtain ⟨D₂, hD₂, hgraft⟩ := d.pairs_change b₁ (fork left' a s₁ b₁)
  have hsp' : s.pairs ⊆ u.pairs :=
    hsp ▸ (fun x hx => d.pairs_mono _ (by
      rw [fork_pairs]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)))
  have hbp' : b₁.pairs ⊆ u.pairs := fun _ hx => d.pairs_mono _ (by
    rw [fork_pairs]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))
  let D₀ : Finset (ChildPair n) := {(a, {s.root, b.root})}
  refine ⟨u, hue, huv.symm ▸ hn, (D₀ ∪ D₁) ∪ D₂, ?_, ?_⟩
  · have h₁ := Finset.card_union_le D₀ D₁
    have h₂ := Finset.card_union_le (D₀ ∪ D₁) D₂
    have h₀ : D₀.card = 1 := Finset.card_singleton _
    omega
  · intro x hx
    rw [htcb] at hx
    have hm := hcut hx
    simp only [fork_pairs, Finset.mem_union, Finset.mem_insert] at hm
    simp only [Finset.mem_union]
    rcases hm with hb | (ha | hs | hb) | hD
    · have hb' : x ∈ (d.plug b₁).pairs := by rwa [hd, hqp]
      have hm := hgraft hb'
      change x ∈ u.pairs ∪ (b₁.pairs ∪ D₂) at hm
      simp only [Finset.mem_union] at hm
      rcases hm with hu | hb₁ | hD₂
      · exact .inl hu
      · exact .inl (hbp' hb₁)
      · exact .inr (.inr hD₂)
    · exact .inr (.inl (.inl (Finset.mem_singleton.mpr ha)))
    · exact .inl (hsp' hs)
    · have hb' : x ∈ (d.plug b₁).pairs := by
        rw [hd, hqp]
        exact c.pairs_mono _ hb
      have hm := hgraft hb'
      change x ∈ u.pairs ∪ (b₁.pairs ∪ D₂) at hm
      simp only [Finset.mem_union] at hm
      rcases hm with hu | hb₁ | hD₂
      · exact .inl hu
      · exact .inl (hbp' hb₁)
      · exact .inr (.inr hD₂)
    · exact .inr (.inl (.inr hD))

private theorem mem_prefix {n : ℕ} (σ : Equiv.Perm (Fin n)) (j x : Fin n) :
    x ∈ prefixTaxa σ j ↔ (σ x).val ≤ j.val := by
  simp [prefixTaxa]

private def label {n : ℕ} (σ : Equiv.Perm (Fin n)) : PlaneTree (Fin n) → ℤ
  | .leaf x => (σ x).val
  | .node l r => -(max (minRank l σ) (minRank r σ) : ℤ)

private theorem Same.label_eq {n : ℕ} {t u : PlaneTree (Fin n)} (h : Same t u)
    (σ : Equiv.Perm (Fin n)) : label σ t = label σ u := by
  cases h with
  | leaf => rfl
  | node hl hr => simp [label, minRank, hl.taxa_eq, hr.taxa_eq]
  | swap hl hr => simp [label, minRank, hl.taxa_eq, hr.taxa_eq, max_comm]

private def attachment {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n)
    (t : PlaneTree (Fin n)) : Option ℤ :=
  match restrict t (prefixTaxa σ (σ x)) with
  | some (.node l r) => some (label σ (siblingSubtree (.node l r) x))
  | _ => none

private theorem occurs_after_first {n : ℕ} {t : PlaneTree (Fin n)} {x y : Fin n}
    (σ : Equiv.Perm (Fin n)) (hx : x ∈ taxa t) (hy : y ∈ taxa t) (hlt : σ y < σ x) :
    ∃ z, attachment σ x t = some z := by
  have hx' : x ∈ prefixTaxa σ (σ x) := (mem_prefix σ _ _).2 le_rfl
  have hy' : y ∈ prefixTaxa σ (σ x) := (mem_prefix σ _ _).2 hlt.le
  have hn : restrict t (prefixTaxa σ (σ x)) ≠ none :=
    fun he => Finset.disjoint_left.mp (restrict_none_iff.mp he) hx hx'
  cases h : restrict t (prefixTaxa σ (σ x)) with
  | none => exact (hn h).elim
  | some u =>
    have hm := restrict_some_taxa h
    cases u with
    | leaf a =>
      have hxa : x ∈ taxa (PlaneTree.leaf a) := hm.symm ▸ Finset.mem_inter.mpr ⟨hx, hx'⟩
      have hya : y ∈ taxa (PlaneTree.leaf a) := hm.symm ▸ Finset.mem_inter.mpr ⟨hy, hy'⟩
      simp only [taxa, Finset.mem_singleton] at hxa hya
      exact (hlt.ne (congrArg σ (hya.trans hxa.symm))).elim
    | node l r => exact ⟨_, by rw [attachment, h]⟩

private theorem attachment_some_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {x : Fin n}
    {t : PlaneTree (Fin n)} {z : ℤ} :
    attachment σ x t = some z ↔
      ∃ l r, restrict t (prefixTaxa σ (σ x)) = some (.node l r) ∧
        label σ (siblingSubtree (.node l r) x) = z := by
  unfold attachment
  split
  · rename_i l r h
    constructor
    · exact fun h' => ⟨l, r, h, Option.some.inj h'⟩
    · rintro ⟨l', r', h', hz⟩
      rw [h] at h'
      obtain ⟨rfl, rfl⟩ := PlaneTree.node.inj (Option.some.inj h')
      exact congrArg some hz
  · rename_i h
    constructor
    · simp
    · rintro ⟨l, r, hl, _⟩
      exact (h l r hl).elim

private theorem attachment_left {n : ℕ} {σ : Equiv.Perm (Fin n)} {x : Fin n}
    {l r : PlaneTree (Fin n)} {z : ℤ} (hx : x ∈ taxa l)
    (hz : attachment σ x l = some z) : attachment σ x (.node l r) = some z := by
  obtain ⟨a, b, hab, hlabel⟩ := attachment_some_iff.mp hz
  have hx' : x ∈ (PlaneTree.node a b).leaves := (mem_taxa _ _).mp
    ((restrict_some_taxa hab).symm ▸
      Finset.mem_inter.mpr ⟨hx, (mem_prefix σ _ _).mpr le_rfl⟩)
  cases hr : restrict r (prefixTaxa σ (σ x)) with
  | none => simpa [attachment, restrict_node, hab, hr, joinRestricted] using hlabel
  | some v =>
    simpa [attachment, restrict_node, hab, hr, joinRestricted, sibling_node, hx']
      using hlabel

private theorem attachment_right {n : ℕ} {σ : Equiv.Perm (Fin n)} {x : Fin n}
    {l r : PlaneTree (Fin n)} {z : ℤ} (hd : Disjoint (taxa l) (taxa r)) (hx : x ∈ taxa r)
    (hz : attachment σ x r = some z) : attachment σ x (.node l r) = some z := by
  obtain ⟨a, b, hab, hlabel⟩ := attachment_some_iff.mp hz
  cases hl : restrict l (prefixTaxa σ (σ x)) with
  | none => simpa [attachment, restrict_node, hab, hl, joinRestricted] using hlabel
  | some v =>
    have hx' : x ∉ v.leaves := by
      intro hm
      have hxv := (mem_taxa v x).mpr hm
      rw [restrict_some_taxa hl] at hxv
      exact Finset.disjoint_left.mp hd (Finset.mem_of_mem_inter_left hxv) hx
    simpa [attachment, restrict_node, hab, hl, joinRestricted, sibling_node, hx']
      using hlabel

private theorem Context.attachment_plug {n : ℕ} (c : Context n) (t : IndexedTree n)
    {σ : Equiv.Perm (Fin n)} {x : Fin n} {z : ℤ} (h : (c.plug t).erase.leaves.Nodup)
    (hx : x ∈ taxa t.erase) (hz : attachment σ x t.erase = some z) :
    attachment σ x (c.plug t).erase = some z := by
  induction c with
  | hole => exact hz
  | left a c r ih =>
    exact attachment_left (c.taxa_subset t hx) (ih (Multiset.nodup_add.mp h).1)
  | right a l c ih =>
    exact attachment_right (taxa_disjoint h) (c.taxa_subset t hx)
      (ih (Multiset.nodup_add.mp h).2.1)

private theorem attachment_of_same {n : ℕ} {t u : PlaneTree (Fin n)} (h : Same t u)
    (hn : t.leaves.Nodup) {x : Fin n} (hx : x ∈ taxa t)
    {σ : Equiv.Perm (Fin n)} {z : ℤ} (hz : attachment σ x t = some z) :
    attachment σ x u = some z := by
  obtain ⟨l, r, hr, hl⟩ := attachment_some_iff.mp hz
  have hr' := h.restrict_same (prefixTaxa σ (σ x))
  rw [hr] at hr'
  unfold attachment
  generalize restrict u (prefixTaxa σ (σ x)) = v at hr' ⊢
  cases hr' with
  | some hs =>
    have hx' : x ∈ (PlaneTree.node l r).leaves := (mem_taxa _ _).mp
      ((restrict_some_taxa hr).symm ▸
        Finset.mem_inter.mpr ⟨hx, (mem_prefix σ _ _).mpr le_rfl⟩)
    have he := (hs.sibling (restrict_nodup hn hr) hx').label_eq σ
    cases hs <;> exact congrArg some (he.symm.trans hl)

private theorem ola_agree {n : ℕ} {t u : PlaneTree (Fin n)} {σ : Equiv.Perm (Fin n)}
    {x : Fin n} {z : ℤ} (ht : attachment σ x t = some z) (hu : attachment σ x u = some z) :
    olaVector t σ (σ x) = olaVector u σ (σ x) := by
  obtain ⟨a, b, ht, htz⟩ := attachment_some_iff.mp ht
  obtain ⟨c, d, hu, huz⟩ := attachment_some_iff.mp hu
  simp only [olaVector, ht, hu, Equiv.symm_apply_apply]
  split_ifs
  · rfl
  · rfl
  · exact htz.trans huz.symm

private theorem olaVector_same {n : ℕ} {t u : PlaneTree (Fin n)} (h : Same t u)
    (hn : t.leaves.Nodup) (σ : Equiv.Perm (Fin n)) {j : Fin n}
    (hx : σ.symm j ∈ taxa t) : olaVector t σ j = olaVector u σ j := by
  unfold olaVector
  split_ifs with h0 h1
  · rfl
  · rfl
  · cases ht : restrict t (prefixTaxa σ j) with
    | none =>
      have hu := h.restrict_same (prefixTaxa σ j)
      rw [ht] at hu
      generalize restrict u (prefixTaxa σ j) = v at hu ⊢
      cases hu
      rfl
    | some r =>
      have hu' := h.restrict_same (prefixTaxa σ j)
      rw [ht] at hu'
      generalize hu : restrict u (prefixTaxa σ j) = v at hu' ⊢
      cases hu' with
      | some hr =>
        have hx' : σ.symm j ∈ r.leaves := (mem_taxa _ _).mp
          ((restrict_some_taxa ht).symm ▸
            Finset.mem_inter.mpr ⟨hx, (mem_prefix σ _ _).mpr (by simp)⟩)
        exact (hr.sibling (restrict_nodup hn ht) hx').label_eq σ

-- A retained pair determines both its children in the other tree, up to order.
private theorem IndexedTree.locate_pair {n : ℕ} (t : IndexedTree n) (a : ℕ)
    (p : Finset (Vertex n)) (h : (a, p) ∈ t.pairs) :
    ∃ (c : Context n) (l r : IndexedTree n),
      c.plug (.node a l r) = t ∧ p = {l.root, r.root} := by
  induction t with
  | leaf x => simp [pairs] at h
  | node b l r ihl ihr =>
    simp only [pairs, Finset.mem_insert, Finset.mem_union, Prod.mk.injEq] at h
    rcases h with ⟨rfl, h⟩ | h | h
    · exact ⟨.hole, l, r, rfl, h⟩
    · obtain ⟨c, l', r', hc, hp⟩ := ihl h
      exact ⟨.left b c r, l', r', congrArg (fun t => IndexedTree.node b t r) hc, hp⟩
    · obtain ⟨c, l', r', hc, hp⟩ := ihr h
      exact ⟨.right b l c, l', r', congrArg (IndexedTree.node b l) hc, hp⟩

private theorem Context.vertices_mono {n : ℕ} (c : Context n) (s : IndexedTree n) :
    s.vertices ≤ (c.plug s).vertices := by
  induction c with
  | hole => exact le_rfl
  | left a c r ih =>
    exact ih.trans ((Multiset.le_add_right _ _).trans (Multiset.le_add_left _ _))
  | right a l c ih =>
    exact ih.trans ((Multiset.le_add_left _ _).trans (Multiset.le_add_left _ _))

private theorem IndexedTree.pair_vertex {n : ℕ} {t : IndexedTree n} {p : ChildPair n}
    (h : p ∈ t.pairs) : Sum.inr p.1 ∈ t.vertices := by
  obtain ⟨c, l, r, hc, _⟩ := t.locate_pair p.1 p.2 h
  rw [← hc]
  exact Multiset.mem_of_le (c.vertices_mono _) (IndexedTree.root_mem (.node p.1 l r))

private theorem Context.nodup_inside {n : ℕ} (c : Context n) (s : IndexedTree n)
    (h : (c.plug s).vertices.Nodup) : s.vertices.Nodup := by
  induction c with
  | hole => exact h
  | left a c r ih => exact ih (IndexedTree.nodup_node h).1
  | right a l c ih => exact ih (IndexedTree.nodup_node h).2.1

private theorem IndexedTree.unique_root {n : ℕ} (t : IndexedTree n)
    (hn : t.vertices.Nodup) {c d : Context n} {s u : IndexedTree n}
    (hc : c.plug s = t) (hd : d.plug u = t) (he : s.root = u.root) :
    s = u := by
  induction t generalizing c d s u with
  | leaf x =>
    cases c <;> cases d <;> simp only [Context.plug, reduceCtorEq] at hc hd
    exact hc.trans hd.symm
  | node a l r ihl ihr =>
    have hnr := (Multiset.nodup_add.mp hn).2.2
    have hnlr := nodup_node hn
    have hnot : Sum.inr a ∉ l.vertices + r.vertices :=
      Multiset.disjoint_left.mp hnr (by simp)
    have hl {c : Context n} {s : IndexedTree n} (h : c.plug s = l) : s.root ∈ l.vertices :=
      h ▸ Multiset.mem_of_le (c.vertices_mono s) s.root_mem
    have hr {c : Context n} {s : IndexedTree n} (h : c.plug s = r) : s.root ∈ r.vertices :=
      h ▸ Multiset.mem_of_le (c.vertices_mono s) s.root_mem
    cases c <;> cases d <;> simp only [Context.plug, IndexedTree.node.injEq] at hc hd
    · exact hc.trans hd.symm
    · have hh : u.root = Sum.inr a := he.symm.trans (congrArg root hc)
      exact (hnot (Multiset.mem_add.mpr (.inl (hh ▸ hl hd.2.1)))).elim
    · have hh : u.root = Sum.inr a := he.symm.trans (congrArg root hc)
      exact (hnot (Multiset.mem_add.mpr (.inr (hh ▸ hr hd.2.2)))).elim
    · have hh : s.root = Sum.inr a := he.trans (congrArg root hd)
      exact (hnot (Multiset.mem_add.mpr (.inl (hh ▸ hl hc.2.1)))).elim
    · exact ihl hnlr.1 hc.2.1 hd.2.1 he
    · exact (Multiset.disjoint_left.mp hnlr.2.2 (hl hc.2.1) (he.symm ▸ hr hd.2.2)).elim
    · have hh : s.root = Sum.inr a := he.trans (congrArg root hd)
      exact (hnot (Multiset.mem_add.mpr (.inr (hh ▸ hr hc.2.2)))).elim
    · exact (Multiset.disjoint_left.mp hnlr.2.2 (hl hd.2.1) (he ▸ hr hc.2.2)).elim
    · exact ihr hnlr.2.1 hc.2.2 hd.2.2 he

private theorem children_of_pair {n : ℕ} {l r s t : IndexedTree n}
    (h : ({l.root, r.root} : Finset (Vertex n)) = {s.root, t.root})
    (hne : l.root ≠ r.root) :
    (l.root = s.root ∧ r.root = t.root) ∨ (l.root = t.root ∧ r.root = s.root) := by
  have hl := Finset.mem_insert_self l.root ({r.root} : Finset (Vertex n))
  have hr : r.root ∈ ({l.root, r.root} : Finset (Vertex n)) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self r.root)
  rw [h] at hl hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl hr
  rcases hl with hl | hl <;> rcases hr with hr | hr
  · exact (hne (hl.trans hr.symm)).elim
  · exact .inl ⟨hl, hr⟩
  · exact .inr ⟨hl, hr⟩
  · exact (hne (hl.trans hr.symm)).elim

private theorem IndexedTree.match_node {n : ℕ} {a : ℕ} {l r t u : IndexedTree n}
    {c : Context n} (ht : t.vertices.Nodup) (hs : (IndexedTree.node a l r).vertices.Nodup)
    (hc : c.plug u = t) (hu : u.root = Sum.inr a)
    (h : (a, {l.root, r.root}) ∈ t.pairs) :
    ∃ (s v : IndexedTree n) (f : Bool),
      u = fork f a s v ∧ l.root = s.root ∧ r.root = v.root := by
  obtain ⟨d, s, v, hd, hp⟩ := t.locate_pair _ _ h
  have he := t.unique_root ht hc hd hu
  rcases children_of_pair hp (root_ne hs) with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact ⟨s, v, true, he, hl, hr⟩
  · exact ⟨v, s, false, he, hl, hr⟩

private def Context.comp {n : ℕ} : Context n → Context n → Context n
  | .hole, d => d
  | .left a c r, d => .left a (c.comp d) r
  | .right a l c, d => .right a l (c.comp d)

private theorem Context.comp_plug {n : ℕ} (c d : Context n) (s : IndexedTree n) :
    (c.comp d).plug s = c.plug (d.plug s) := by
  induction c with
  | hole => rfl
  | left a c r ih => exact congrArg (fun t => IndexedTree.node a t r) ih
  | right a l c ih => exact congrArg (IndexedTree.node a l) ih

private theorem Context.child_contexts {n : ℕ} (c : Context n) (f : Bool) (a : ℕ)
    (s v t : IndexedTree n) (h : c.plug (fork f a s v) = t) :
    (∃ d : Context n, d.plug s = t) ∧ (∃ d : Context n, d.plug v = t) := by
  cases f
  · exact ⟨⟨c.comp (.right a v .hole), (c.comp_plug _ _).trans h⟩,
      ⟨c.comp (.left a .hole s), (c.comp_plug _ _).trans h⟩⟩
  · exact ⟨⟨c.comp (.left a .hole v), (c.comp_plug _ _).trans h⟩,
      ⟨c.comp (.right a s .hole), (c.comp_plug _ _).trans h⟩⟩

private theorem IndexedTree.clean_same {n : ℕ} {s t u : IndexedTree n} (hs : s.vertices.Nodup)
    (ht : t.vertices.Nodup) (h : s.pairs ⊆ t.pairs) {c : Context n} (hc : c.plug u = t)
    (hr : u.root = s.root) : Same s.erase u.erase := by
  induction s generalizing c u with
  | leaf x =>
    cases u with
    | leaf y =>
      have he := Sum.inl.inj hr
      subst y
      exact .leaf x
    | node a l r => cases hr
  | node a l r ihl ihr =>
    have hp : (a, {l.root, r.root}) ∈ t.pairs := h (Finset.mem_insert_self _ _)
    obtain ⟨v, w, f, rfl, hl, hw⟩ := match_node ht hs hc hr hp
    obtain ⟨⟨cl, hcl⟩, ⟨cr, hcr⟩⟩ := c.child_contexts f a v w t hc
    have hnlr := nodup_node hs
    have hleft := ihl hnlr.1 (fun _ hx => h (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ hx))) hcl hl.symm
    have hright := ihr hnlr.2.1 (fun _ hx => h (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ hx))) hcr hw.symm
    cases f
    · exact .swap hleft hright
    · exact .node hleft hright

private def missing {n : ℕ} (P : Finset (ChildPair n)) (t : IndexedTree n) : ℕ :=
  (t.pairs \ P).card

private theorem missing_zero {n : ℕ} {P : Finset (ChildPair n)} {t : IndexedTree n} :
    missing P t = 0 ↔ t.pairs ⊆ P := by
  rw [missing, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]

private theorem missing_node {n : ℕ} {P : Finset (ChildPair n)} {a : ℕ} {l r : IndexedTree n}
    (hn : (IndexedTree.node a l r).vertices.Nodup) :
    missing P (.node a l r) = missing P l + missing P r +
      (if (a, {l.root, r.root}) ∈ P then 0 else 1) := by
  let p : ChildPair n := (a, {l.root, r.root})
  have hd : Disjoint l.pairs r.pairs := by
    exact Finset.disjoint_left.mpr fun _ hl hr =>
      Multiset.disjoint_left.mp (IndexedTree.nodup_node hn).2.2
        (IndexedTree.pair_vertex hl) (IndexedTree.pair_vertex hr)
  have hnot : p ∉ l.pairs ∪ r.pairs := by
    intro h
    have hm : Sum.inr a ∈ l.vertices + r.vertices :=
      (Finset.mem_union.mp h).elim
        (fun hl => Multiset.mem_add.mpr (.inl (IndexedTree.pair_vertex hl)))
        (fun hr => Multiset.mem_add.mpr (.inr (IndexedTree.pair_vertex hr)))
    exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp hn).2.2 (by simp) hm
  have hdu : Disjoint (l.pairs \ P) (r.pairs \ P) :=
    hd.mono Finset.sdiff_subset Finset.sdiff_subset
  have he : (l.pairs ∪ r.pairs) \ P = (l.pairs \ P) ∪ (r.pairs \ P) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact or_and_right
  have hn' : p ∉ (l.pairs \ P) ∪ (r.pairs \ P) :=
    fun h => hnot ((Finset.mem_union.mp h).elim
      (fun hl => Finset.mem_union_left _ (Finset.sdiff_subset hl))
      (fun hr => Finset.mem_union_right _ (Finset.sdiff_subset hr)))
  change (insert p (l.pairs ∪ r.pairs) \ P).card =
    (l.pairs \ P).card + (r.pairs \ P).card + if p ∈ P then 0 else 1
  by_cases hp : p ∈ P
  · have h : insert p (l.pairs ∪ r.pairs) \ P = (l.pairs ∪ r.pairs) \ P := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      exact ⟨fun ⟨hm, hx⟩ => ⟨hm.resolve_left fun e => hx (e.symm ▸ hp), hx⟩,
        fun ⟨hm, hx⟩ => ⟨.inr hm, hx⟩⟩
    rw [h, he, Finset.card_union_of_disjoint hdu, ite_eq_left hp, add_zero]
  · have h : insert p (l.pairs ∪ r.pairs) \ P = insert p ((l.pairs ∪ r.pairs) \ P) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      exact ⟨fun ⟨hm, hx⟩ => hm.elim Or.inl (fun h => .inr ⟨h, hx⟩),
        fun h => h.elim (fun e => ⟨.inl e, e.symm ▸ hp⟩) (fun ⟨h, hx⟩ => ⟨.inr h, hx⟩)⟩
    rw [h, he, Finset.card_insert_of_notMem hn', Finset.card_union_of_disjoint hdu, ite_eq_right hp]

private def Favored {n : ℕ} (P : Finset (ChildPair n)) : IndexedTree n → Prop
  | .leaf _ => True
  | .node _ l r => (missing P l = 0 → missing P r = 0) ∧ Favored P l ∧ Favored P r

private theorem orient {n : ℕ} (P : Finset (ChildPair n)) (t : IndexedTree n) :
    ∃ s : IndexedTree n, s.root = t.root ∧ s.vertices = t.vertices ∧ s.pairs = t.pairs ∧
      Same t.erase s.erase ∧ Favored P s := by
  induction t with
  | leaf x => exact ⟨.leaf x, rfl, rfl, rfl, .leaf x, trivial⟩
  | node a l r ihl ihr =>
    obtain ⟨l', hlr, hlv, hlp, hls, hlf⟩ := ihl
    obtain ⟨r', hrr, hrv, hrp, hrs, hrf⟩ := ihr
    by_cases hp : missing P l' = 0 → missing P r' = 0
    · exact ⟨.node a l' r', rfl, by simp [IndexedTree.vertices, hlv, hrv],
        by simp [IndexedTree.pairs, hlp, hrp, hlr, hrr], .node hls hrs, hp, hlf, hrf⟩
    · refine ⟨.node a r' l', rfl, ?_, ?_, .swap hls hrs, ?_, hrf, hlf⟩
      · simp [IndexedTree.vertices, hlv, hrv, add_comm]
      · rw [IndexedTree.pairs_swap]
        simp [IndexedTree.pairs, hlp, hrp, hlr, hrr]
      · intro hr
        exact (hp fun _ => hr).elim

private def IndexedTree.leafList {n : ℕ} : IndexedTree n → List (Fin n)
  | .leaf x => [x]
  | .node _ l r => l.leafList ++ r.leafList

private theorem IndexedTree.leafList_val {n : ℕ} (t : IndexedTree n) :
    (t.leafList : Multiset (Fin n)) = t.erase.leaves := by
  induction t with
  | leaf => rfl
  | node _ l r hl hr =>
    change (l.leafList : Multiset (Fin n)) + r.leafList = l.erase.leaves + r.erase.leaves
    rw [hl, hr]

private theorem IndexedTree.mem_leafList {n : ℕ} (t : IndexedTree n) (x : Fin n) :
    x ∈ t.leafList ↔ x ∈ taxa t.erase := by
  rw [mem_taxa, ← t.leafList_val]
  rfl

private def Ranked {n : ℕ} (σ : Equiv.Perm (Fin n)) : IndexedTree n → Prop
  | .leaf _ => True
  | .node _ l r =>
    (∀ x ∈ taxa l.erase, ∀ y ∈ taxa r.erase, σ x < σ y) ∧ Ranked σ l ∧ Ranked σ r

private theorem ranked_of_idxOf {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : IndexedTree n)
    (ht : t.erase.leaves.Nodup) (offset : ℕ)
    (hr : ∀ x ∈ t.leafList, (σ x).val = offset + t.leafList.idxOf x) :
    Ranked σ t := by
  induction t generalizing offset with
  | leaf => trivial
  | node a l r ihl ihr =>
    have hd := Multiset.nodup_add.mp ht
    have hinl (x : Fin n) (hx : x ∈ l.leafList) : (σ x).val = offset + l.leafList.idxOf x := by
      rw [hr x (List.mem_append_left _ hx), IndexedTree.leafList, List.idxOf_append_of_mem hx]
    have hinr (x : Fin n) (hx : x ∈ r.leafList) :
        (σ x).val = (offset + l.leafList.length) + r.leafList.idxOf x := by
      have hnot : x ∉ l.leafList := fun hl =>
        Finset.disjoint_left.mp (taxa_disjoint ht) ((l.mem_leafList x).mp hl)
          ((r.mem_leafList x).mp hx)
      rw [hr x (List.mem_append_right _ hx), IndexedTree.leafList,
        List.idxOf_append_of_notMem hnot, Nat.add_assoc]
    refine ⟨?_, ihl hd.1 _ hinl, ihr hd.2.1 _ hinr⟩
    intro x hx y hy
    have hxl := (l.mem_leafList x).mpr hx
    have hyl := (r.mem_leafList y).mpr hy
    have hlt := List.idxOf_lt_length_of_mem hxl
    change (σ x).val < (σ y).val
    rw [hinl x hxl, hinr y hyl]
    omega

private theorem exists_ranked {n : ℕ} (t : IndexedTree n)
    (ht : t.erase.leaves = (Finset.univ : Finset (Fin n)).val) :
    ∃ σ : Equiv.Perm (Fin n), Ranked σ t := by
  have hnd : t.leafList.Nodup := by
    change (t.leafList : Multiset (Fin n)).Nodup
    rw [t.leafList_val, ht]
    exact Finset.univ.nodup
  have hm (x : Fin n) : x ∈ t.leafList := by
    rw [t.mem_leafList, IndexedTree.full_taxa ht]
    exact Finset.mem_univ x
  have hlen : t.leafList.length = n := by
    simpa using congrArg Multiset.card (t.leafList_val.trans ht)
  let σ := (List.Nodup.getEquivOfForallMemList t.leafList hnd hm).symm.trans (finCongr hlen)
  refine ⟨σ, ranked_of_idxOf σ t (ht.symm ▸ Finset.univ.nodup) 0 ?_⟩
  intro x _
  rw [Nat.zero_add]
  exact List.Nodup.getEquivOfForallMemList_symm_apply_val t.leafList hnd hm x

private theorem minRank_attained {n : ℕ} (t : PlaneTree (Fin n)) (σ : Equiv.Perm (Fin n)) :
    ∃ x ∈ taxa t, (σ x).val = minRank t σ ∧
      ∀ y ∈ taxa t, minRank t σ ≤ (σ y).val := by
  let S := (taxa t).image fun x => (σ x).val
  have hS : S.Nonempty := (taxa_nonempty t).image _
  have hlen : 0 < (S.sort (· ≤ ·)).length := by
    rw [Finset.length_sort]
    exact hS.card_pos
  have hmin : minRank t σ = S.min' hS := by
    unfold minRank
    change (S.sort (· ≤ ·))[0]?.getD 0 = _
    rw [List.getElem?_eq_getElem hlen, Option.getD_some, Finset.sorted_zero_eq_min']
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
  exact ⟨x, hx, he.trans hmin.symm, fun y hy => hmin ▸
    Finset.min'_le S _ (Finset.mem_image_of_mem _ hy)⟩

private theorem minRank_restrict {n : ℕ} {t u : PlaneTree (Fin n)} {σ : Equiv.Perm (Fin n)}
    {j : Fin n} (h : restrict t (prefixTaxa σ j) = some u) :
    minRank u σ = minRank t σ := by
  obtain ⟨x, hx, hrx, hleast⟩ := minRank_attained t σ
  obtain ⟨y, hy, hry, hleast'⟩ := minRank_attained u σ
  rw [restrict_some_taxa h] at hy
  have hx' : x ∈ taxa u := by
    rw [restrict_some_taxa h]
    exact Finset.mem_inter.mpr ⟨hx, (mem_prefix σ _ _).2
      (hrx.le.trans ((hleast y (Finset.mem_of_mem_inter_left hy)).trans
        ((mem_prefix σ _ _).1 (Finset.mem_of_mem_inter_right hy))))⟩
  exact le_antisymm ((hleast' x hx').trans hrx.le)
    ((hleast y (Finset.mem_of_mem_inter_left hy)).trans hry.le)

private theorem restrict_seen {n : ℕ} {t : PlaneTree (Fin n)} {σ : Equiv.Perm (Fin n)}
    {j : Fin n} (h : minRank t σ ≤ j.val) :
    ∃ u, restrict t (prefixTaxa σ j) = some u := by
  obtain ⟨x, hx, hx', _⟩ := minRank_attained t σ
  cases hr : restrict t (prefixTaxa σ j) with
  | none =>
    exact (Finset.disjoint_left.mp (restrict_none_iff.mp hr) hx
      ((mem_prefix σ _ _).2 (hx'.le.trans h))).elim
  | some u => exact ⟨u, rfl⟩

private theorem restrict_first {n : ℕ} {t : PlaneTree (Fin n)} {σ : Equiv.Perm (Fin n)}
    {x : Fin n} (hn : t.leaves.Nodup) (hx : x ∈ taxa t)
    (hf : ∀ y ∈ taxa t, σ x ≤ σ y) :
    restrict t (prefixTaxa σ (σ x)) = some (.leaf x) := by
  obtain ⟨u, hu⟩ := restrict_seen ((minRank_attained t σ).choose_spec.2.2 x hx)
  have htax : taxa u = {x} := by
    rw [restrict_some_taxa hu]
    ext y
    simp only [Finset.mem_inter, Finset.mem_singleton, mem_prefix]
    exact ⟨fun ⟨hy, hle⟩ => σ.injective (le_antisymm hle (hf y hy)),
      fun he => he.symm ▸ ⟨hx, le_rfl⟩⟩
  have hleaf : u = .leaf x := by
    cases u with
    | leaf y =>
      have hy : y ∈ taxa (.leaf y) := by simp [taxa]
      rw [htax, Finset.mem_singleton] at hy
      rw [hy]
    | node l r =>
      obtain ⟨a, ha⟩ := taxa_nonempty l
      obtain ⟨b, hb⟩ := taxa_nonempty r
      have ha' : a ∈ ({x} : Finset (Fin n)) := htax ▸ Finset.mem_union_left _ ha
      have hb' : b ∈ ({x} : Finset (Fin n)) := htax ▸ Finset.mem_union_right _ hb
      rw [Finset.mem_singleton] at ha' hb'
      exact (Finset.disjoint_left.mp (taxa_disjoint (restrict_nodup hn hu)) ha
        (ha'.trans hb'.symm ▸ hb)).elim
  rw [hu, hleaf]

private theorem quiet_agrees {n : ℕ} {T U s : IndexedTree n} {c : Context n}
    (hc : c.plug s = T) (hT : T.erase.leaves.Nodup) (hU : U.erase.leaves.Nodup)
    (hTv : T.vertices.Nodup) (hUv : U.vertices.Nodup)
    (hm : missing U.pairs s = 0) {σ : Equiv.Perm (Fin n)} {x y : Fin n}
    (hx : x ∈ taxa s.erase) (hy : y ∈ taxa s.erase) (hxy : σ y < σ x) :
    olaVector T.erase σ (σ x) = olaVector U.erase σ (σ x) := by
  have hsn := c.erase_nodup_inside s (hc.symm ▸ hT)
  obtain ⟨z, hz⟩ := occurs_after_first σ hx hy hxy
  have hsub := missing_zero.mp hm
  have hs : ∃ (d : Context n) (u : IndexedTree n), d.plug u = U ∧ u.root = s.root := by
    cases s with
    | leaf a =>
      have hax : x = a := by simpa [IndexedTree.erase, taxa] using hx
      have hay : y = a := by simpa [IndexedTree.erase, taxa] using hy
      exact (hxy.ne (congrArg σ (hay.trans hax.symm))).elim
    | node a l r =>
      obtain ⟨d, l', r', hd, _⟩ := U.locate_pair a _ (hsub (Finset.mem_insert_self _ _))
      exact ⟨d, .node a l' r', hd, rfl⟩
  obtain ⟨d, u, hd, hr⟩ := hs
  have hsame := IndexedTree.clean_same (c.nodup_inside s (hc.symm ▸ hTv)) hUv hsub hd hr
  have hleft := c.attachment_plug s (hc.symm ▸ hT) hx hz
  have hright := d.attachment_plug u (hd.symm ▸ hU) (hsame.taxa_eq ▸ hx)
    (attachment_of_same hsame hsn hx hz)
  exact ola_agree (hc ▸ hleft) (hd ▸ hright)

private theorem fork_nodup {n : ℕ} {f : Bool} {a : ℕ} {l r : IndexedTree n}
    (h : (fork f a l r).erase.leaves.Nodup) :
    l.erase.leaves.Nodup ∧ r.erase.leaves.Nodup ∧ Disjoint (taxa l.erase) (taxa r.erase) := by
  cases f
  · exact ⟨(Multiset.nodup_add.mp h).2.1, (Multiset.nodup_add.mp h).1, (taxa_disjoint h).symm⟩
  · exact ⟨(Multiset.nodup_add.mp h).1, (Multiset.nodup_add.mp h).2.1, taxa_disjoint h⟩

private theorem restricted_fork_label {n : ℕ} (f : Bool) (a : ℕ) (l r : IndexedTree n)
    (σ : Equiv.Perm (Fin n)) (j : Fin n)
    (hl : minRank l.erase σ ≤ minRank r.erase σ) (hr : minRank r.erase σ ≤ j.val) :
    ∃ v, restrict (fork f a l r).erase (prefixTaxa σ j) = some v ∧
      label σ v = -(minRank r.erase σ : ℤ) := by
  obtain ⟨l', hl'⟩ := restrict_seen (hl.trans hr)
  obtain ⟨r', hr'⟩ := restrict_seen hr
  have hmax : max (minRank l' σ) (minRank r' σ) = minRank r.erase σ := by
    rw [minRank_restrict hl', minRank_restrict hr', max_eq_right hl]
  cases f
  · refine ⟨.node r' l', ?_, ?_⟩
    · simp [fork, IndexedTree.erase, restrict_node, hl', hr', joinRestricted]
    · have hc := congrArg (fun k : ℕ => -(k : ℤ)) hmax
      simpa only [label, Nat.cast_max, max_comm] using hc
  · refine ⟨.node l' r', ?_, ?_⟩
    · simp [fork, IndexedTree.erase, restrict_node, hl', hr', joinRestricted]
    · have hc := congrArg (fun k : ℕ => -(k : ℤ)) hmax
      simpa only [label, Nat.cast_max] using hc

private theorem attachment_fork {n : ℕ} (f : Bool) (a : ℕ) (l r : IndexedTree n)
    (σ : Equiv.Perm (Fin n)) (x : Fin n) (v : PlaneTree (Fin n))
    (hn : (fork f a l r).erase.leaves.Nodup) (hx : x ∈ taxa r.erase)
    (hl : restrict l.erase (prefixTaxa σ (σ x)) = some v)
    (hr : restrict r.erase (prefixTaxa σ (σ x)) = some (.leaf x)) :
    attachment σ x (fork f a l r).erase = some (label σ v) := by
  cases f
  · simp [fork, IndexedTree.erase, attachment, restrict_node, hl, hr, joinRestricted,
      sibling_node, PlaneTree.leaves]
  · have hnot : x ∉ v.leaves := by
      intro hm
      have ht := (mem_taxa _ _).mpr hm
      rw [restrict_some_taxa hl] at ht
      exact Finset.disjoint_left.mp (fork_nodup hn).2.2
        (Finset.mem_of_mem_inter_left ht) hx
    simp [fork, IndexedTree.erase, attachment, restrict_node, hl, hr, joinRestricted,
      sibling_node, hnot]

private def corridorDepth {n : ℕ} (P : Finset (ChildPair n)) : IndexedTree n → ℕ
  | .leaf _ => 0
  | .node a l r =>
    if (a, {l.root, r.root}) ∈ P ∧ missing P l ≠ 0 ∧ missing P r = 0 then
      min (corridorDepth P l + 1) 2
    else 0

private theorem corridorDepth_le {n : ℕ} (P : Finset (ChildPair n)) (t : IndexedTree n) :
    corridorDepth P t ≤ 2 := by
  cases t with
  | leaf => exact Nat.zero_le _
  | node =>
    rw [corridorDepth]
    split
    · exact min_le_right _ _
    · exact Nat.zero_le _

private theorem corridor_open {n : ℕ} {P : Finset (ChildPair n)} {t : IndexedTree n}
    (h : 0 < corridorDepth P t) :
    ∃ a l r, t = .node a l r ∧ (a, {l.root, r.root}) ∈ P ∧
      missing P r = 0 ∧ corridorDepth P t ≤ corridorDepth P l + 1 := by
  cases t with
  | leaf => exact (Nat.lt_irrefl 0 h).elim
  | node a l r =>
    by_cases hp : (a, {l.root, r.root}) ∈ P ∧ missing P l ≠ 0 ∧ missing P r = 0
    · exact ⟨a, l, r, rfl, hp.1, hp.2.2, by
        rw [corridorDepth, ite_eq_left hp]
        exact min_le_left _ _⟩
    · rw [corridorDepth, ite_eq_right hp] at h
      exact (Nat.lt_irrefl 0 h).elim

private theorem fork_taxa {n : ℕ} (f : Bool) (a : ℕ) (l r : IndexedTree n) :
    taxa (fork f a l r).erase = taxa l.erase ∪ taxa r.erase := by
  cases f
  · exact Finset.union_comm _ _
  · rfl

-- Once two lower side branches have appeared, the last of their first ranks
-- labels the sibling at the next attachment, regardless of the tree below them.
private theorem corridor_agrees {n : ℕ} {T U : IndexedTree n}
    (hT : T.erase.leaves.Nodup) (hU : U.erase.leaves.Nodup)
    (hTv : T.vertices.Nodup) (hUv : U.vertices.Nodup)
    {a : ℕ} {l r : IndexedTree n} {c : Context n}
    (hc : c.plug (.node a l r) = T) (hp : (a, {l.root, r.root}) ∈ U.pairs)
    (hq : missing U.pairs r = 0) (hdepth : 2 ≤ corridorDepth U.pairs l)
    {σ : Equiv.Perm (Fin n)} (hrank : Ranked σ (.node a l r)) {x : Fin n}
    (hx : x ∈ taxa r.erase) :
    olaVector T.erase σ (σ x) = olaVector U.erase σ (σ x) := by
  by_cases hy : ∃ y ∈ taxa r.erase, σ y < σ x
  · obtain ⟨y, hy, hlt⟩ := hy
    have hcr : (c.comp (.right a l .hole)).plug r = T := (c.comp_plug _ _).trans hc
    exact quiet_agrees hcr hT hU hTv hUv hq hx hy hlt
  have hfirst : ∀ y ∈ taxa r.erase, σ x ≤ σ y :=
    fun y hy' => le_of_not_gt (fun h => hy ⟨y, hy', h⟩)
  obtain ⟨b, l₂, r₁, rfl, hp₁, hq₁, hd₁⟩ :=
    corridor_open (show 0 < corridorDepth U.pairs l by omega)
  obtain ⟨d, l₃, r₂, rfl, hp₂, hq₂, _⟩ :=
    corridor_open (show 0 < corridorDepth U.pairs l₂ by omega)
  let t₂ := IndexedTree.node d l₃ r₂
  let t₁ := IndexedTree.node b t₂ r₁
  have hs := c.nodup_inside _ (hc.symm ▸ hTv)
  have hs₁ := (IndexedTree.nodup_node hs).1
  have hs₂ := (IndexedTree.nodup_node hs₁).1
  have hn := c.erase_nodup_inside _ (hc.symm ▸ hT)
  obtain ⟨c₀, L, R, hc₀, _⟩ := U.locate_pair _ _ hp
  obtain ⟨u₁, v₀, f₀, he₀, hu₁, hv₀⟩ :=
    IndexedTree.match_node hUv hs hc₀ rfl hp
  rw [he₀] at hc₀
  obtain ⟨⟨c₁, hc₁⟩, ⟨d₀, hd₀⟩⟩ := c₀.child_contexts f₀ a u₁ v₀ U hc₀
  obtain ⟨u₂, v₁, f₁, he₁, hu₂, hv₁⟩ :=
    IndexedTree.match_node hUv hs₁ hc₁ hu₁.symm hp₁
  have hc₁' := hc₁
  rw [he₁] at hc₁'
  obtain ⟨⟨c₂, hc₂⟩, ⟨d₁, hd₁⟩⟩ := c₁.child_contexts f₁ b u₂ v₁ U hc₁'
  obtain ⟨u₃, v₂, f₂, he₂, _, hv₂⟩ :=
    IndexedTree.match_node hUv hs₂ hc₂ hu₂.symm hp₂
  have hc₂' := hc₂
  rw [he₂] at hc₂'
  obtain ⟨_, ⟨d₂, hd₂⟩⟩ := c₂.child_contexts f₂ d u₃ v₂ U hc₂'
  have hsame₀ := IndexedTree.clean_same (IndexedTree.nodup_node hs).2.1 hUv
    (missing_zero.mp hq) hd₀ hv₀.symm
  have hsame₁ := IndexedTree.clean_same (IndexedTree.nodup_node hs₁).2.1 hUv
    (missing_zero.mp hq₁) hd₁ hv₁.symm
  have hsame₂ := IndexedTree.clean_same (IndexedTree.nodup_node hs₂).2.1 hUv
    (missing_zero.mp hq₂) hd₂ hv₂.symm
  have hmin : minRank r₁.erase σ = minRank v₁.erase σ := by
    unfold minRank
    rw [hsame₁.taxa_eq]
  obtain ⟨w, hw, hwmin, _⟩ := minRank_attained r₁.erase σ
  obtain ⟨y, hy⟩ := taxa_nonempty r₂.erase
  have hyl : y ∈ taxa t₂.erase := Finset.mem_union_right _ hy
  have hwl : w ∈ taxa t₁.erase := Finset.mem_union_right _ hw
  have hyr : y ∈ taxa u₂.erase := by
    rw [he₂, fork_taxa]
    exact Finset.mem_union_right _ (hsame₂.taxa_eq ▸ hy)
  have hlt : (σ y).val < (σ w).val := hrank.2.1.1 y hyl w hw
  have hseen : minRank r₁.erase σ ≤ (σ x).val :=
    hwmin.symm.le.trans (hrank.1 w hwl x hx).le
  have hbefore : minRank t₂.erase σ ≤ minRank r₁.erase σ :=
    ((minRank_attained t₂.erase σ).choose_spec.2.2 y hyl).trans (hlt.le.trans hwmin.le)
  have hbefore' : minRank u₂.erase σ ≤ minRank v₁.erase σ :=
    ((minRank_attained u₂.erase σ).choose_spec.2.2 y hyr).trans
      (hlt.le.trans (hwmin.trans hmin).le)
  obtain ⟨v, hvl, hv⟩ := restricted_fork_label true b t₂ r₁ σ (σ x) hbefore hseen
  obtain ⟨v', hvl', hv'⟩ :=
    restricted_fork_label f₁ b u₂ v₁ σ (σ x) hbefore' (hmin ▸ hseen)
  have hnr := Multiset.nodup_add.mp hn
  have hu₀ := c₀.erase_nodup_inside _ (hc₀.symm ▸ hU)
  have hx' : x ∈ taxa v₀.erase := hsame₀.taxa_eq ▸ hx
  have hn' := (fork_nodup hu₀).2.1
  have hvl'' : restrict u₁.erase (prefixTaxa σ (σ x)) = some v' := he₁.symm ▸ hvl'
  have hattach := attachment_fork true a t₁ r σ x v hn hx hvl
    (restrict_first hnr.2.1 hx hfirst)
  have hattach' := attachment_fork f₀ a u₁ v₀ σ x v' hu₀ hx' hvl''
    (restrict_first hn' hx' fun y hy => hfirst y (hsame₀.taxa_eq.symm ▸ hy))
  rw [hv] at hattach
  rw [hv', ← hmin] at hattach'
  exact ola_agree
    (hc ▸ c.attachment_plug _ (hc.symm ▸ hT) (Finset.mem_union_right _ hx) hattach)
    (hc₀ ▸ c₀.attachment_plug _ (hc₀.symm ▸ hU) (by
      rw [fork_taxa]
      exact Finset.mem_union_right _ hx') hattach')

private def disagreements {n : ℕ} (σ : Equiv.Perm (Fin n)) (T U s : IndexedTree n) :
    Finset (Fin n) :=
  (taxa s.erase).filter fun x => olaVector T.erase σ (σ x) ≠ olaVector U.erase σ (σ x)

private theorem disagreements_node {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {T U l r : IndexedTree n} {a : ℕ} (hn : (IndexedTree.node a l r).erase.leaves.Nodup) :
    (disagreements σ T U (.node a l r)).card =
      (disagreements σ T U l).card + (disagreements σ T U r).card := by
  have h : disagreements σ T U (.node a l r) =
      disagreements σ T U l ∪ disagreements σ T U r := by
    ext x
    simp only [disagreements, IndexedTree.erase, taxa, Finset.mem_filter, Finset.mem_union]
    exact or_and_right
  rw [h, Finset.card_union_of_disjoint]
  exact (taxa_disjoint hn).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

-- A shared chain can contribute a discrepancy at each of its two lowest
-- side branches. Missing pairs and branches with missing pairs in both
-- children account for the remaining possibilities.
private theorem disagreement_bound {n : ℕ} {T U : IndexedTree n}
    (hT : T.erase.leaves.Nodup) (hU : U.erase.leaves.Nodup)
    (hTv : T.vertices.Nodup) (hUv : U.vertices.Nodup)
    {σ : Equiv.Perm (Fin n)} (s : IndexedTree n) (c : Context n) (hc : c.plug s = T)
    (hf : Favored U.pairs s) (hrank : Ranked σ s) :
    (missing U.pairs s = 0 → (disagreements σ T U s).card ≤ 1) ∧
      (missing U.pairs s ≠ 0 → 4 + (disagreements σ T U s).card ≤
        8 * missing U.pairs s + corridorDepth U.pairs s) := by
  have hclean (s : IndexedTree n) (c : Context n) (hc : c.plug s = T)
      (hzero : missing U.pairs s = 0) : (disagreements σ T U s).card ≤ 1 := by
    obtain ⟨y, hy, hmin, hleast⟩ := minRank_attained s.erase σ
    have he : disagreements σ T U s ⊆ {y} := by
      intro x hx
      rw [Finset.mem_singleton]
      by_contra hxy
      obtain ⟨hm, hne⟩ := Finset.mem_filter.mp hx
      have hlt : σ y < σ x :=
        lt_of_le_of_ne (hmin.le.trans (hleast x hm))
          (fun he => hxy (σ.injective he.symm))
      exact hne (quiet_agrees hc hT hU hTv hUv hzero hm hy hlt)
    exact (Finset.card_le_card he).trans_eq (Finset.card_singleton y)
  induction s generalizing c with
  | leaf x =>
    refine ⟨hclean _ _ hc, ?_⟩
    intro hn
    exact (hn (missing_zero.mpr (by simp [IndexedTree.pairs]))).elim
  | node a l r ihl ihr =>
    refine ⟨hclean _ _ hc, ?_⟩
    intro hnonzero
    have hnode := c.nodup_inside _ (hc.symm ▸ hTv)
    have hnode' := c.erase_nodup_inside _ (hc.symm ▸ hT)
    have hcl : (c.comp (.left a .hole r)).plug l = T := (c.comp_plug _ _).trans hc
    have hcr : (c.comp (.right a l .hole)).plug r = T := (c.comp_plug _ _).trans hc
    obtain ⟨hcleanl, hnonl⟩ := ihl _ hcl hf.2.1 hrank.2.1
    obtain ⟨hcleanr, hnonr⟩ := ihr _ hcr hf.2.2 hrank.2.2
    have hbnd (t : IndexedTree n)
        (hzero : missing U.pairs t = 0 → (disagreements σ T U t).card ≤ 1)
        (hnon : missing U.pairs t ≠ 0 → 4 + (disagreements σ T U t).card ≤
          8 * missing U.pairs t + corridorDepth U.pairs t) :
        (disagreements σ T U t).card ≤ 8 * missing U.pairs t + 1 := by
      by_cases hm : missing U.pairs t = 0
      · have := hzero hm
        omega
      · have := hnon hm
        have := corridorDepth_le U.pairs t
        omega
    rw [missing_node hnode, disagreements_node hnode']
    by_cases hp : (a, {l.root, r.root}) ∈ U.pairs
    · rw [ite_eq_left hp, add_zero]
      have hl : missing U.pairs l ≠ 0 := by
        intro hzero
        apply hnonzero
        rw [missing_node hnode, ite_eq_left hp, hzero, hf.1 hzero]
      by_cases hzero : missing U.pairs r = 0
      · rw [corridorDepth, ite_eq_left ⟨hp, hl, hzero⟩, hzero, add_zero]
        have hb := hnonl hl
        have hd := corridorDepth_le U.pairs l
        by_cases hlt : corridorDepth U.pairs l < 2
        · have := hcleanr hzero
          rw [min_eq_left (by omega)]
          omega
        · have he : disagreements σ T U r = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro x hx
            obtain ⟨hm, hne⟩ := Finset.mem_filter.mp hx
            exact hne (corridor_agrees hT hU hTv hUv hc hp hzero (by omega) hrank hm)
          rw [he, Finset.card_empty, add_zero, min_eq_right (by omega)]
          omega
      · have h₁ := hnonl hl
        have h₂ := hnonr hzero
        have hd₁ := corridorDepth_le U.pairs l
        have hd₂ := corridorDepth_le U.pairs r
        omega
    · rw [ite_eq_right hp]
      have h₁ := hbnd l hcleanl hnonl
      have h₂ := hbnd r hcleanr hnonr
      omega

private theorem singleton_cluster {n : ℕ} {t : PlaneTree (Fin n)} {x : Fin n}
    (hx : x ∈ taxa t) : {x} ∈ clusters t := by
  induction t with
  | leaf y =>
    have he : x = y := by simpa [taxa] using hx
    subst y
    exact root_cluster _
  | node l r ihl ihr =>
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ihl hx))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ihr hx))

private theorem tree_of_singleton {n : ℕ} {t : PlaneTree (Fin n)} {x : Fin n}
    (h : t.leaves = {x}) : t = .leaf x := by
  cases t with
  | leaf y =>
    have he : y = x := Multiset.singleton_inj.mp h
    rw [he]
  | node l r =>
    have hcard := congrArg Multiset.card h
    have hl : 0 < l.leaves.card :=
      Nat.pos_of_ne_zero fun hz => l.leaves_ne_zero (Multiset.card_eq_zero.mp hz)
    have hr : 0 < r.leaves.card :=
      Nat.pos_of_ne_zero fun hz => r.leaves_ne_zero (Multiset.card_eq_zero.mp hz)
    simp only [PlaneTree.leaves, Multiset.card_add, Multiset.card_singleton] at hcard
    omega

private theorem Context.cluster_inside {n : ℕ} (c : Context n) (s : IndexedTree n)
    {A : Finset (Fin n)} (hA : A ∈ clusters s.erase) :
    A ∈ clusters (c.plug s).erase := by
  induction c with
  | hole => exact hA
  | left a c r ih => exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ih)
  | right a l c ih => exact Finset.mem_insert_of_mem (Finset.mem_union_right _ ih)

private theorem Context.leaves_eq {n : ℕ} (c : Context n) {s t : IndexedTree n}
    (h : s.erase.leaves = t.erase.leaves) : (c.plug s).erase.leaves = (c.plug t).erase.leaves := by
  induction c with
  | hole => exact h
  | left a c r ih => exact congrArg (· + r.erase.leaves) ih
  | right a l c ih => exact congrArg (l.erase.leaves + ·) ih

private theorem restrict_singleton_leaf {n : ℕ} {t : PlaneTree (Fin n)} {x : Fin n}
    (hn : t.leaves.Nodup) (hx : x ∈ taxa t) : restrict t {x} = some (.leaf x) := by
  induction t with
  | leaf a =>
    have he : a = x := by simpa [taxa, eq_comm] using hx
    subst a
    simp [restrict]
  | node l r ihl ihr =>
    rw [restrict_node]
    by_cases hL : x ∈ taxa l <;> by_cases hR : x ∈ taxa r
    · exact (Finset.disjoint_left.mp (taxa_disjoint hn) hL hR).elim
    · have hR' : restrict r {x} = none := restrict_none_iff.mpr
        (Finset.disjoint_left.mpr fun y hy hmem => hR (Finset.mem_singleton.mp hmem ▸ hy))
      rw [ihl (Multiset.nodup_add.mp hn).1 hL, hR']
      rfl
    · have hL' : restrict l {x} = none := restrict_none_iff.mpr
        (Finset.disjoint_left.mpr fun y hy hmem => hL (Finset.mem_singleton.mp hmem ▸ hy))
      rw [hL', ihr (Multiset.nodup_add.mp hn).2.1 hR]
      rfl
    · exact ((Finset.mem_union.mp hx).elim hL hR).elim

private theorem promote_leaf {n : ℕ} (c : Context n) (s : IndexedTree n) (x : Fin n)
    (hx : x ∈ taxa s.erase) (hproper : ({x} : Finset (Fin n)) ≠ taxa s.erase)
    (hfull : (c.plug s).erase.leaves = (Finset.univ : Finset (Fin n)).val) :
    ∃ r : IndexedTree n, s.erase.leaves = {x} + r.erase.leaves ∧
      IsRSPRStep (c.plug s).erase (c.plug (.node 0 (.leaf x) r)).erase := by
  have hnodup : (c.plug s).erase.leaves.Nodup := hfull.symm ▸ Finset.univ.nodup
  have hsn := c.erase_nodup_inside s hnodup
  obtain ⟨d, p, b, f, a, hd, hp, hb⟩ :=
    s.decompose hsn (singleton_cluster hx) hproper
  let r := d.plug b
  let u := IndexedTree.node 0 (.leaf x) r
  have hxe : p.erase = .leaf x := by
    rw [restrict_singleton_leaf hsn hx] at hp
    exact (Option.some.inj hp).symm
  have hv : s.erase.leaves = {x} + r.erase.leaves := by
    have hctx (d : Context n) (z b : IndexedTree n) :
        (d.plug z).erase.leaves + b.erase.leaves =
          (d.plug b).erase.leaves + z.erase.leaves := by
      induction d with
      | hole => exact add_comm _ _
      | left a d r ih =>
        change ((d.plug z).erase.leaves + r.erase.leaves) + b.erase.leaves =
          ((d.plug b).erase.leaves + r.erase.leaves) + z.erase.leaves
        rw [add_right_comm, ih, add_right_comm]
      | right a l d ih =>
        change (l.erase.leaves + (d.plug z).erase.leaves) + b.erase.leaves =
          (l.erase.leaves + (d.plug b).erase.leaves) + z.erase.leaves
        rw [add_assoc, ih, ← add_assoc]
    have hh := hctx d (fork f a p b) b
    rw [← hd] at hh
    have hfork : (fork f a p b).erase.leaves = {x} + b.erase.leaves := by
      cases f
      · change b.erase.leaves + p.erase.leaves = _
        rw [hxe, PlaneTree.leaves, add_comm]
      · change p.erase.leaves + b.erase.leaves = _
        rw [hxe, PlaneTree.leaves]
    rw [hfork] at hh
    exact add_right_cancel (hh.trans (by ac_rfl))
  have he : s.erase.leaves = u.erase.leaves := hv
  have hfull' := (c.leaves_eq he).symm.trans hfull
  have hnodup' : (c.plug u).erase.leaves.Nodup := hfull'.symm ▸ Finset.univ.nodup
  have hn' := c.erase_nodup_inside u hnodup'
  have hxu : x ∈ taxa u.erase := Finset.mem_union_left _ (by simp [IndexedTree.erase, taxa])
  have hcompl : restrict u.erase ({x} : Finset (Fin n))ᶜ = some r.erase := by
    have hdis := taxa_disjoint hn'
    have hall : taxa r.erase ⊆ ({x} : Finset (Fin n))ᶜ := by
      intro y hy
      apply Finset.mem_compl.mpr
      intro hm
      exact Finset.disjoint_left.mp hdis (by simpa [IndexedTree.erase, taxa] using hm) hy
    have hno : x ∉ ({x} : Finset (Fin n))ᶜ := by simp
    change restrict (.node (.leaf x) r.erase) _ = _
    rw [restrict_node, restrict_all hall, restrict, ite_eq_right hno]
    rfl
  refine ⟨r, hv, hfull, hfull', {x}, Finset.singleton_nonempty x, ?_,
    c.cluster_inside _ (singleton_cluster hx), c.cluster_inside _ (singleton_cluster hxu), ?_, ?_⟩
  · intro hh
    apply hproper (Finset.Subset.antisymm (Finset.singleton_subset_iff.mpr hx) ?_)
    rw [hh]
    exact Finset.subset_univ _
  · rw [restrict_singleton_leaf hnodup (c.taxa_subset s hx),
      restrict_singleton_leaf hnodup' (c.taxa_subset u hxu)]
  · rw [c.restrict_compl s r hnodup (Finset.singleton_subset_iff.mpr hx) hb,
      c.restrict_compl u r hnodup' (Finset.singleton_subset_iff.mpr hxu) hcompl]

private def ladder {n : ℕ} : Fin n → List (Fin n) → IndexedTree n
  | x, [] => .leaf x
  | x, y :: ys => .node 0 (.leaf x) (ladder y ys)

private theorem reach_ladder {n : ℕ} (c : Context n) (s : IndexedTree n)
    (x : Fin n) (xs : List (Fin n))
    (hs : s.erase.leaves = (↑(x :: xs) : Multiset (Fin n)))
    (hfull : (c.plug s).erase.leaves = (Finset.univ : Finset (Fin n)).val) :
    Relation.ReflTransGen IsRSPRStep (c.plug s).erase (c.plug (ladder x xs)).erase := by
  induction xs generalizing c s x with
  | nil =>
    have he := tree_of_singleton hs
    have halign (d : Context n) :
        (d.plug s).erase = (d.plug (IndexedTree.leaf x)).erase := by
      induction d with
      | hole => exact he
      | left a d r ih => exact congrArg (fun t => PlaneTree.node t r.erase) ih
      | right a l d ih => exact congrArg (PlaneTree.node l.erase) ih
    rw [ladder, halign]
  | cons y ys ih =>
    have hnodup := c.erase_nodup_inside s (hfull.symm ▸ Finset.univ.nodup)
    have hnd : (x :: y :: ys).Nodup := by
      change (↑(x :: y :: ys) : Multiset (Fin n)).Nodup
      rwa [← hs]
    have hne : y ≠ x := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
    have hx : x ∈ taxa s.erase := by simp [mem_taxa, hs]
    have hy : y ∈ taxa s.erase := by simp [mem_taxa, hs]
    have hproper : ({x} : Finset (Fin n)) ≠ taxa s.erase :=
      fun he => hne (Finset.mem_singleton.mp (he.symm ▸ hy))
    obtain ⟨r, hr, hstep⟩ := promote_leaf c s x hx hproper hfull
    have hr' : r.erase.leaves = (↑(y :: ys) : Multiset (Fin n)) :=
      add_left_cancel (hr.symm.trans hs)
    let d := c.comp (.right 0 (.leaf x) .hole)
    have hde (r : IndexedTree n) : (d.plug r).erase =
        (c.plug (.node 0 (.leaf x) r)).erase :=
      congrArg IndexedTree.erase (c.comp_plug _ _)
    have hdown := ih d r y hr' (by rw [hde]; exact hstep.2.1)
    rw [hde, hde] at hdown
    exact (Relation.ReflTransGen.single hstep).trans hdown

private theorem exact_reachable {n : ℕ} (T T' : PlaneTree (Fin n))
    (hT : T.leaves = (Finset.univ : Finset (Fin n)).val)
    (hT' : T'.leaves = (Finset.univ : Finset (Fin n)).val) :
    Relation.ReflTransGen IsRSPRStep T T' := by
  have hm : ∃ x : Fin n, ∃ xs : List (Fin n),
      (↑(x :: xs) : Multiset (Fin n)) = (Finset.univ : Finset (Fin n)).val := by
    have hv : (Finset.univ : Finset (Fin n)).val ≠ 0 := hT ▸ T.leaves_ne_zero
    obtain ⟨xs, hxs⟩ :=
      Quotient.exists_rep ((Finset.univ : Finset (Fin n)).val : Multiset (Fin n))
    cases xs with
    | nil => exact (hv hxs.symm).elim
    | cons x xs => exact ⟨x, xs, hxs⟩
  obtain ⟨x, xs, hxs⟩ := hm
  obtain ⟨s, rfl, _, _⟩ := IndexedTree.index_exists T (hT.symm ▸ Finset.univ.nodup) 0
  obtain ⟨u, rfl, _, _⟩ := IndexedTree.index_exists T' (hT'.symm ▸ Finset.univ.nodup) 0
  have h₁ := reach_ladder Context.hole s x xs (hT.trans hxs.symm) hT
  have h₂ := reach_ladder Context.hole u x xs (hT'.trans hxs.symm) hT'
  have hsym {s t : PlaneTree (Fin n)} (h : IsRSPRStep s t) : IsRSPRStep t s := by
    obtain ⟨hs, ht, A, hn, hp, hl, hr, hv, hw⟩ := h
    exact ⟨ht, hs, A, hn, hp, hr, hl, hv.symm, hw.symm⟩
  have reverse {s t : PlaneTree (Fin n)} (h : Relation.ReflTransGen IsRSPRStep s t) :
      Relation.ReflTransGen IsRSPRStep t s := by
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact (Relation.ReflTransGen.single (hsym hstep)).trans ih
  exact h₁.trans (reverse h₂)

private theorem reachable_of_exact {n : ℕ} {T T' : PlaneTree (Fin n)}
    (h : Relation.ReflTransGen IsRSPRStep T T') : ∃ k, RSPRReachIn k T T' := by
  suffices ∃ (k : ℕ) (f : Fin (k + 1) → PlaneTree (Fin n)),
      f 0 = T ∧ f (Fin.last k) = T' ∧
        ∀ i : Fin k, IsRSPRStep (f i.castSucc) (f i.succ) by
    obtain ⟨k, f, h₀, hlast, hs⟩ := this
    exact ⟨k, f, h₀, congrArg clusters hlast, hs⟩
  induction h with
  | refl => exact ⟨0, fun _ => T, rfl, rfl, Fin.elim0⟩
  | @tail s t _ hstep ih =>
    obtain ⟨k, f, h₀, hlast, hs⟩ := ih
    let g : Fin (k + 2) → PlaneTree (Fin n) := Fin.snoc f t
    refine ⟨k + 1, g, ?_, Fin.snoc_last _ _, ?_⟩
    · have hzero : g (0 : Fin (k + 1)).castSucc = f 0 := Fin.snoc_castSucc _ _ _
      exact hzero.trans h₀
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [show g (Fin.last k).castSucc = f (Fin.last k) from Fin.snoc_castSucc _ _ _,
          show g (Fin.last k).succ = t from Fin.snoc_last _ _, hlast]
        exact hstep
      · have he : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
        rw [he, show g j.castSucc.castSucc = f j.castSucc from Fin.snoc_castSucc _ _ _,
          show g j.succ.castSucc = f j.succ from Fin.snoc_castSucc _ _ _]
        exact hs j

private theorem IndexedTree.follow_path {n k : ℕ} (t : IndexedTree n) (ht : t.vertices.Nodup)
    (f : Fin (k + 1) → PlaneTree (Fin n)) (h₀ : f 0 = t.erase)
    (hs : ∀ i : Fin k, IsRSPRStep (f i.castSucc) (f i.succ)) :
    ∃ u : IndexedTree n, u.erase = f (Fin.last k) ∧ u.vertices.Nodup ∧
      ∃ D : Finset (ChildPair n), D.card ≤ 3 * k ∧ t.pairs ⊆ u.pairs ∪ D := by
  have aux (i : ℕ) (hi : i ≤ k) :
      ∃ u : IndexedTree n, u.erase = f ⟨i, by omega⟩ ∧ u.vertices.Nodup ∧
        ∃ D : Finset (ChildPair n), D.card ≤ 3 * i ∧ t.pairs ⊆ u.pairs ∪ D := by
    induction i with
    | zero => exact ⟨t, h₀.symm, ht, ∅, by simp, fun _ h => Finset.mem_union_left _ h⟩
    | succ i ih =>
      obtain ⟨v, hv, hvn, D, hD, hsub⟩ := ih (by omega)
      let j : Fin k := ⟨i, by omega⟩
      obtain ⟨u, hu, hun, E, hE, hstep⟩ :=
        v.follow_step (f j.succ) hvn (by rw [hv]; exact hs j)
      refine ⟨u, hu, hun, E ∪ D, ?_, ?_⟩
      · have := Finset.card_union_le E D
        omega
      · intro p hp
        have h := hsub hp
        rw [← Finset.union_assoc]
        rcases Finset.mem_union.mp h with hv | hD
        · exact Finset.mem_union_left _ (hstep hv)
        · exact Finset.mem_union_right _ hD
  exact aux k le_rfl

private theorem count_disagreements {n : ℕ} (σ : Equiv.Perm (Fin n)) (s u : IndexedTree n)
    (hs : s.erase.leaves = (Finset.univ : Finset (Fin n)).val) :
    olaDist σ s.erase u.erase = (disagreements σ s u s).card := by
  have he : Finset.univ.filter (fun j => olaVector s.erase σ j ≠ olaVector u.erase σ j) =
      (disagreements σ s u s).map σ.toEmbedding := by
    ext j
    simp [disagreements, IndexedTree.full_taxa hs]
  unfold olaDist hammingDist
  rw [he, Finset.card_map]

private theorem ordering_of_reach {n k : ℕ} {T T' : PlaneTree (Fin n)}
    (hT : T.leaves = (Finset.univ : Finset (Fin n)).val)
    (hT' : T'.leaves = (Finset.univ : Finset (Fin n)).val)
    (hreach : RSPRReachIn k T T') :
    ∃ σ : Equiv.Perm (Fin n), olaDist σ T T' ≤ 28 * k := by
  obtain ⟨f, h₀, hlast, hstep⟩ := hreach
  have hTn : T.leaves.Nodup := hT.symm ▸ Finset.univ.nodup
  have hT'n : T'.leaves.Nodup := hT'.symm ▸ Finset.univ.nodup
  cases k with
  | zero =>
    have he : f (Fin.last 0) = T := h₀
    have hsame := same_of_clusters_eq hTn hT'n (he ▸ hlast)
    let σ : Equiv.Perm (Fin n) := 1
    refine ⟨σ, ?_⟩
    have heq : olaVector T σ = olaVector T' σ :=
      funext fun j => olaVector_same hsame hTn σ
        ((IndexedTree.full_taxa hT).symm ▸ Finset.mem_univ (σ.symm j))
    simp [olaDist, heq]
  | succ k =>
    have hfn : (f (Fin.last (k + 1))).leaves.Nodup :=
      (hstep (Fin.last k)).2.1.symm ▸ Finset.univ.nodup
    obtain ⟨t, ht, htv, _⟩ := IndexedTree.index_exists T hTn 0
    obtain ⟨u, hu, huv, D, hD, hsub⟩ := t.follow_path htv f (h₀.trans ht.symm) hstep
    obtain ⟨s, _, hsv, hsp, hsame, hf⟩ := orient u.pairs t
    have hsfull : s.erase.leaves = (Finset.univ : Finset (Fin n)).val :=
      hsame.leaves.symm.trans (ht ▸ hT)
    have hU := same_of_clusters_eq (hu.symm ▸ hfn) hT'n (hu.symm ▸ hlast)
    obtain ⟨σ, hσ⟩ := exists_ranked s hsfull
    have hb := disagreement_bound (hsfull.symm ▸ Finset.univ.nodup) (hu.symm ▸ hfn)
      (hsv.symm ▸ htv) huv s Context.hole rfl hf hσ
    dsimp only [Context.plug] at hb
    have hcnt : missing u.pairs s ≤ 3 * (k + 1) := by
      apply (Finset.card_le_card ?_).trans hD
      intro p hp
      obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hp
      exact (Finset.mem_union.mp (hsub (hsp ▸ hm))).resolve_left hn
    have hbnd : (disagreements σ s u s).card ≤ 28 * (k + 1) := by
      by_cases hz : missing u.pairs s = 0
      · have := hb.1 hz
        omega
      · have := hb.2 hz
        have := corridorDepth_le u.pairs s
        omega
    have hsvec : olaVector T σ = olaVector s.erase σ := by
      rw [← ht]
      funext j
      apply olaVector_same hsame (ht.symm ▸ hTn)
      rw [IndexedTree.full_taxa (ht ▸ hT)]
      exact Finset.mem_univ _
    have huvec : olaVector u.erase σ = olaVector T' σ := by
      funext j
      apply olaVector_same hU (hu.symm ▸ hfn)
      rw [IndexedTree.full_taxa (hu ▸ (hstep (Fin.last k)).2.1)]
      exact Finset.mem_univ _
    exact ⟨σ, by
      have heq : olaDist σ T T' = olaDist σ s.erase u.erase := by
        simp only [olaDist, hsvec, huvec]
      rw [heq, count_disagreements σ s u hsfull]
      exact hbnd⟩

/-- For any two rooted binary phylogenetic trees `T`, `T'` on the taxa `Fin n` (singletons
included), given as planar trees whose leaves are the taxa, each exactly once, there is a leaf
ordering `σ` with `d^σ_OLA(T, T') ≤ 28 * d_rSPR(T, T')`, and hence the OLA measure satisfies
`d*_OLA(T, T') ≤ 28 * d_rSPR(T, T')`. Whether
the constant 28 can be lowered is open (Problem 2 of the source).

Source: S. Linz, K. St. John, C. Semple and K. Wicke, "Order-dependent
dissimilarity measures on phylogenetic trees", Journal of Mathematical Biology
92(4) (2026), 53, Theorem 1, Theorem 3, Lemmas 2 and 3, Problem 2,
https://doi.org/10.1007/s00285-026-02373-7 (preprint arXiv:2507.11254). -/
public theorem olaMeasure_bounded_by_rsprDist {n : ℕ} (T T' : PlaneTree (Fin n))
    (hT : T.leaves = (Finset.univ : Finset (Fin n)).val)
    (hT' : T'.leaves = (Finset.univ : Finset (Fin n)).val) :
    (∃ σ : Equiv.Perm (Fin n), olaDist σ T T' ≤ 28 * rsprDist T T') ∧
      olaMeasure T T' ≤ 28 * rsprDist T T'
    := by
  obtain ⟨k, hk⟩ := reachable_of_exact (exact_reachable T T' hT hT')
  have hr : RSPRReachIn (rsprDist T T') T T' :=
    Nat.sInf_mem (s := {k | RSPRReachIn k T T'}) ⟨k, hk⟩
  obtain ⟨σ, hσ⟩ := ordering_of_reach hT hT' hr
  refine ⟨⟨σ, hσ⟩, ?_⟩
  exact (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ))).trans hσ

end OLAMeasureBoundWanted

end Biology

end WantedExt
