/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RandomChordCrossings
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Interleaved breakpoint clusters

In the **unpadded roadmap model**, an intrachromosomal structural variant is the closed interval
between its two breakpoints. Two variants are adjacent exactly when their four endpoints strictly
alternate. A cluster is a whole connected component, not necessarily a clique (ShatterSeek
tutorial, §2.1). The intervals of a finite component cover its span. With finitely many variant
indices, there is a maximum cluster size; if there is at least one variant, a component attains it.
The chromosome's coordinate type need not be finite.

ShatterSeek's implementation expands each interval by one base at both ends before testing
overlap. For a family consisting of `[10, 20]` and `[22, 30]`, the unpadded graph has two isolated
vertices; ShatterSeek merges the pair because the padded intervals meet at `21`. Strictly
increasing coordinate changes preserve the unpadded graph, not necessarily the ±1 bp rule.

Interleaving alone is not a chromothripsis call: this model uses neither copy number nor join
orientation. The random-chord expectation in `MathlibExt.Combinatorics.RandomChordCrossings`
is for the whole matching, not a cluster selected after observing the variants.

## References

- ShatterSeek tutorial, §2.1, “Detection of clusters of interleaved SVs” (connected components),
  <https://github.com/parklab/ShatterSeek/blob/master/inst/tutorial/tutorial.pdf>.
- Cortés-Ciriano et al., *Comprehensive analysis of chromothripsis in 2,658 human cancers using
  whole-genome sequencing*, Fig. 1 and Methods, “Characterization of chromothripsis events using
  ShatterSeek”, <https://doi.org/10.1038/s41588-019-0576-7>.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.InterleavedBreakpoints

open MathlibExt.Combinatorics.RandomChordCrossings (Chord crossingGraph)

export MathlibExt.Combinatorics.RandomChordCrossings (Interleaved)

variable {α β ι : Type*} [LinearOrder α] [LinearOrder β]

/-- The two breakpoints of an intrachromosomal variant, in increasing coordinate order. -/
abbrev BreakpointInterval (α : Type*) [LinearOrder α] := Chord α

/-- Two closed breakpoint intervals are disjoint when one ends strictly before the other begins. -/
def DisjointIntervals (u v : BreakpointInterval α) : Prop :=
  u.right < v.left ∨ v.right < u.left

/-- Two breakpoint intervals are nested when either contains the other, allowing equal endpoints. -/
def Nested (u v : BreakpointInterval α) : Prop :=
  (u.left ≤ v.left ∧ v.right ≤ u.right) ∨ (v.left ≤ u.left ∧ u.right ≤ v.right)

/-- For two breakpoint intervals, nesting is equivalent to containment of either closed set
in the other. -/
theorem nested_iff_subset (u v : BreakpointInterval α) : Nested u v ↔
    Set.Icc v.left v.right ⊆ Set.Icc u.left u.right ∨
    Set.Icc u.left u.right ⊆ Set.Icc v.left v.right := by
  simp only [Nested, Set.Icc_subset_Icc_iff u.lt.le, Set.Icc_subset_Icc_iff v.lt.le]

/-- Interleaving implies that the closed intervals meet, neither interval contains the other,
and the intervals are not disjoint. The later left endpoint witnesses the intersection. -/
theorem interleaved_overlap {u v : BreakpointInterval α} (h : Interleaved u v) :
    (Set.Icc u.left u.right ∩ Set.Icc v.left v.right).Nonempty ∧
      ¬ Nested u v ∧ ¬ DisjointIntervals u v := by
  refine ⟨?_, ?_⟩
  · rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · exact ⟨v.left, ⟨h₁.le, h₂.le⟩, le_rfl, v.lt.le⟩
    · exact ⟨u.left, ⟨le_rfl, u.lt.le⟩, h₁.le, h₂.le⟩
  · grind [Interleaved, Nested, DisjointIntervals]

/-- Disjoint closed breakpoint intervals cannot be nested. -/
theorem not_nested_of_disjoint {u v : BreakpointInterval α} (h : DisjointIntervals u v) :
    ¬ Nested u v := by
  grind [DisjointIntervals, Nested, u.lt, v.lt]

/-- Unless an interval ends exactly where the other starts, the pair is disjoint, nested or
strictly interleaved. In particular this holds for four pairwise distinct endpoints. -/
theorem disjoint_or_nested_or_interleaved (u v : BreakpointInterval α)
    (huv : u.right ≠ v.left) (hvu : v.right ≠ u.left) :
    DisjointIntervals u v ∨ Nested u v ∨ Interleaved u v := by
  grind [DisjointIntervals, Nested, Interleaved]

/-- The unpadded roadmap model joins two variant indices exactly when their endpoints strictly
alternate. Its connected components are the clusters (ShatterSeek tutorial, §2.1). Unlike the
implementation, it does not expand either interval by ±1 bp: `[10, 20]` and `[22, 30]` have no
edge here, but their padded intervals meet at `21`. Only the unpadded graph is claimed to be
invariant under arbitrary strictly increasing coordinate maps. -/
abbrev interleavingGraph (V : ι → BreakpointInterval α) : SimpleGraph ι := crossingGraph V

/-- Given a family of joins on one chromosome, an interleaved cluster is a whole connected
component of the interleaving graph, including a singleton for each isolated join. -/
abbrev interleavedCluster (V : ι → BreakpointInterval α) := (interleavingGraph V).ConnectedComponent

/-- Cluster size is the natural cardinality of the component's variant indices: their number
when finite, and zero by the `Set.ncard` convention for infinite sets. -/
noncomputable def clusterSize {V : ι → BreakpointInterval α} (C : interleavedCluster V) : ℕ :=
  C.supp.ncard

/-- With finitely many variant indices, the maximum cluster size is the largest component
size, or zero if there are no variants. -/
noncomputable def maxClusterSize (V : ι → BreakpointInterval α) [Finite ι] : ℕ := by
  classical
  let _ := Fintype.ofFinite (interleavedCluster V)
  exact Finset.univ.sup (clusterSize (V := V))

/-- With finitely many variant indices, every cluster size is bounded by the maximum. -/
theorem clusterSize_le_max {V : ι → BreakpointInterval α} [Finite ι] (C : interleavedCluster V) :
    clusterSize C ≤ maxClusterSize V := by
  classical
  let _ := Fintype.ofFinite (interleavedCluster V)
  exact Finset.le_sup (Finset.mem_univ C)

/-- With finitely many variant indices and at least one variant, some component attains the
maximum. The maximizing component need not be unique. -/
theorem exists_largest_cluster (V : ι → BreakpointInterval α) [Finite ι] [Nonempty ι] :
    ∃ C : interleavedCluster V, clusterSize C = maxClusterSize V := by
  classical
  let _ := Fintype.ofFinite (interleavedCluster V)
  obtain ⟨C, _, hC⟩ := Finset.univ.exists_max_image (clusterSize (V := V)) Finset.univ_nonempty
  exact ⟨C, le_antisymm (clusterSize_le_max C) (Finset.sup_le hC)⟩

/-- Applying a strictly increasing coordinate map to both breakpoints gives a valid join
in the target order with these mapped endpoints. -/
def BreakpointInterval.map (u : BreakpointInterval α) (f : α → β) (hf : StrictMono f) :
    BreakpointInterval β := ⟨f u.left, f u.right, hf u.lt⟩

/-- A strictly increasing coordinate map preserves and reflects nesting of two joins. -/
@[simp] theorem nested_map_iff (u v : BreakpointInterval α) (f : α → β) (hf : StrictMono f) :
    Nested (u.map f hf) (v.map f hf) ↔ Nested u v := by
  simp [Nested, BreakpointInterval.map, hf.le_iff_le]

/-- A strictly increasing coordinate map preserves and reflects interleaving of two joins. -/
@[simp] theorem interleaved_map_iff (u v : BreakpointInterval α) (f : α → β) (hf : StrictMono f) :
    Interleaved (u.map f hf) (v.map f hf) ↔ Interleaved u v := by
  simp [Interleaved, BreakpointInterval.map, hf.lt_iff_lt]

/-- A strictly increasing coordinate map leaves the unpadded graph on variant indices
unchanged, even if it is not surjective. This does not assert invariance of ±1 bp padding. -/
theorem interleavingGraph_map (V : ι → BreakpointInterval α) (f : α → β) (hf : StrictMono f) :
    interleavingGraph (fun i => (V i).map f hf) = interleavingGraph V := by
  ext i j
  exact interleaved_map_iff _ _ f hf

/-- Two variant indices belong to the same cluster after a strictly increasing relabeling if
and only if they belonged to the same cluster before relabeling. -/
theorem sameCluster_map_iff (V : ι → BreakpointInterval α) (f : α → β) (hf : StrictMono f)
    (i j : ι) :
    (interleavingGraph (fun k => (V k).map f hf)).connectedComponentMk i =
      (interleavingGraph (fun k => (V k).map f hf)).connectedComponentMk j ↔
    (interleavingGraph V).connectedComponentMk i =
      (interleavingGraph V).connectedComponentMk j := by
  rw [interleavingGraph_map V f hf]

/-- If every other variant is either disjoint from or nested with `i`, then `i` has no edge. -/
theorem isolated_of_disjoint_or_nested (V : ι → BreakpointInterval α) (i : ι)
    (h : ∀ j, j ≠ i → DisjointIntervals (V i) (V j) ∨ Nested (V i) (V j)) :
    (interleavingGraph V).IsIsolated i := by
  intro j hij
  obtain ⟨_, hn, hd⟩ := interleaved_overlap hij
  exact (h j (fun e => (interleavingGraph V).loopless.irrefl i (e ▸ hij))).elim hd hn

/-- If variant `i` has no interleaving neighbor, its whole component has exactly one vertex. -/
theorem clusterSize_of_isolated {V : ι → BreakpointInterval α} {i : ι}
    (hi : (interleavingGraph V).IsIsolated i) :
    clusterSize ((interleavingGraph V).connectedComponentMk i) = 1 := by
  have hs : ((interleavingGraph V).connectedComponentMk i).supp = {i} := by
    ext j
    constructor
    · intro hj
      by_contra hne
      have hr := SimpleGraph.ConnectedComponent.exact hj
      obtain ⟨k, hk⟩ := (interleavingGraph V).mem_support.mp
        (SimpleGraph.mem_support_of_reachable (Ne.symm hne) hr.symm)
      exact hi k hk
    · rintro rfl
      rfl
  simp [clusterSize, hs]

/-- The genomic region covered by a component is the union of the closed intervals of precisely
its member variants. -/
def clusterRegion {V : ι → BreakpointInterval α} (C : interleavedCluster V) : Set α :=
  ⋃ i ∈ C.supp, Set.Icc (V i).left (V i).right

private theorem propagate {G : SimpleGraph ι} {i j : ι} {P : ι → Prop}
    (h : G.Reachable i j) (hi : P i) (hs : ∀ a b, G.Adj a b → P a → P b) : P j := by
  rw [G.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hi
  | tail _ hab ih => exact hs _ _ hab ih

/-- If `l` realizes the smallest left breakpoint in a component and `r` realizes its largest
right breakpoint, the union of its closed intervals is exactly the closed interval between
these extrema. This also holds for infinite components that attain both extrema. -/
theorem clusterRegion_eq_Icc {V : ι → BreakpointInterval α} (C : interleavedCluster V)
    {l r : ι} (hl : l ∈ C.supp) (hr : r ∈ C.supp)
    (hmin : ∀ i ∈ C.supp, (V l).left ≤ (V i).left)
    (hmax : ∀ i ∈ C.supp, (V i).right ≤ (V r).right) :
    clusterRegion C = Set.Icc (V l).left (V r).right := by
  ext x
  change (x ∈ ⋃ i ∈ C.supp, Set.Icc (V i).left (V i).right) ↔ _
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨i, hi, hx, hx'⟩
    exact ⟨(hmin i hi).trans hx, hx'.trans (hmax i hi)⟩
  · rintro ⟨hx, hx'⟩
    by_contra hgap
    have below (i : ι) (hi : i ∈ C.supp) (hle : (V i).left ≤ x) : (V i).right < x :=
      lt_of_not_ge fun hge => hgap ⟨i, hi, hle, hge⟩
    have hend := propagate (P := fun i => i ∈ C.supp ∧ (V i).right < x)
      (C.reachable_of_mem_supp hl hr) ⟨hl, below l hl hx⟩ (by
        rintro i j hij ⟨hi, hix⟩
        have hj := C.mem_supp_of_adj_mem_supp hi hij
        have hji : (V j).left < (V i).right := by
          rcases hij with h | h
          · exact h.2.1
          · exact h.1.trans (V i).lt
        exact ⟨hj, below j hj (hji.trans hix).le⟩)
    exact (not_lt_of_ge hx') hend.2

/-- Every finite component has a member with minimum left breakpoint and one with maximum
right breakpoint, and its covered region is the entire closed interval between them. -/
theorem finite_cluster_span {V : ι → BreakpointInterval α} (C : interleavedCluster V)
    (hfin : C.supp.Finite) : ∃ l ∈ C.supp, ∃ r ∈ C.supp,
    (∀ i ∈ C.supp, (V l).left ≤ (V i).left) ∧ (∀ i ∈ C.supp, (V i).right ≤ (V r).right) ∧
      clusterRegion C = Set.Icc (V l).left (V r).right := by
  have hne := hfin.toFinset_nonempty.mpr C.nonempty_supp
  obtain ⟨l, hl, hmin⟩ := hfin.toFinset.exists_min_image (fun i => (V i).left) hne
  obtain ⟨r, hr, hmax⟩ := hfin.toFinset.exists_max_image (fun i => (V i).right) hne
  simp only [Set.Finite.mem_toFinset] at hl hr hmin hmax
  exact ⟨l, hl, r, hr, hmin, hmax, clusterRegion_eq_Icc C hl hr hmin hmax⟩

end Domains.Biology.CancerGenomics.InterleavedBreakpoints
