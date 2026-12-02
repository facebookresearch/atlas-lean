/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Interleaved breakpoint clusters

On one linearly ordered chromosome, each variant joins two distinct breakpoints. Two joins
are adjacent exactly when their endpoints strictly alternate. A cluster is a connected
component, not necessarily a clique. Its closed intervals cover the entire span between its
extreme breakpoints when the component is finite. Only endpoint order matters for the graph.
For `k` chords paired uniformly at `2k` ordered sites, a given pair crosses with probability
`1/3`. The expected number of crossings is `choose k 2 / 3`, and the probability of seeing at
most half that many is at most `24 k / choose k 2` for `k ≥ 2`. These combinatorial statements
concern all chords, not a component selected after observing the graph.

Cortés-Ciriano et al., *Comprehensive analysis of chromothripsis in 2,658 human cancers using
whole-genome sequencing*, Fig. 1 and Methods, “Characterization of chromothripsis events using
ShatterSeek”, <https://doi.org/10.1038/s41588-019-0576-7>. Interleaving is one signature,
not a sufficient calling rule; neither copy number nor join orientation is an input here.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Genomics.InterleavedBreakpoints

variable {α β ι : Type*} [LinearOrder α] [LinearOrder β]

/-- The two breakpoints of one intrachromosomal join, listed in strictly increasing order. -/
structure BreakpointInterval (α : Type*) [LinearOrder α] where
  /-- The smaller breakpoint. -/
  left : α
  /-- The larger breakpoint. -/
  right : α
  /-- The two breakpoints are distinct and in increasing order. -/
  lt : left < right

/-- Two closed breakpoint intervals are disjoint when one ends strictly before the other begins. -/
def DisjointIntervals (u v : BreakpointInterval α) : Prop :=
  u.right < v.left ∨ v.right < u.left

/-- Two breakpoint intervals are nested when either contains the other, allowing equal endpoints. -/
def Nested (u v : BreakpointInterval α) : Prop :=
  (u.left ≤ v.left ∧ v.right ≤ u.right) ∨ (v.left ≤ u.left ∧ u.right ≤ v.right)

/-- Two joins interleave when their four endpoints strictly alternate in either order. -/
def Interleaved (u v : BreakpointInterval α) : Prop :=
  (u.left < v.left ∧ v.left < u.right ∧ u.right < v.right) ∨
    (v.left < u.left ∧ u.left < v.right ∧ v.right < u.right)

/-- For two breakpoint intervals, nesting is equivalent to containment of either closed set
in the other. -/
theorem nested_iff_subset (u v : BreakpointInterval α) : Nested u v ↔
    Set.Icc v.left v.right ⊆ Set.Icc u.left u.right ∨
    Set.Icc u.left u.right ⊆ Set.Icc v.left v.right := by
  simp only [Nested, Set.Icc_subset_Icc_iff u.lt.le, Set.Icc_subset_Icc_iff v.lt.le]

/-- If `u` interleaves `v`, then `v` interleaves `u`. -/
theorem interleaved_symm {u v : BreakpointInterval α} (h : Interleaved u v) : Interleaved v u :=
  h.symm

/-- No breakpoint interval interleaves itself. -/
theorem not_interleaved_self (u : BreakpointInterval α) : ¬ Interleaved u u := by
  simp [Interleaved]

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

/-- For an indexed family of variants on one chromosome, edges join exactly the interleaved
pairs. Distinct indices with the same endpoints are not adjacent. -/
def interleavingGraph (V : ι → BreakpointInterval α) : SimpleGraph ι where
  Adj i j := Interleaved (V i) (V j)
  symm := ⟨fun _ _ => interleaved_symm⟩
  loopless := ⟨fun i => not_interleaved_self (V i)⟩

/-- Given a family of joins on one chromosome, an interleaved cluster is a whole connected
component of the interleaving graph, including a singleton for each isolated join. -/
abbrev interleavedCluster (V : ι → BreakpointInterval α) := (interleavingGraph V).ConnectedComponent

/-- Cluster size is the natural cardinality of the component's variant indices: their number
when finite, and zero by the `Set.ncard` convention for infinite sets. -/
noncomputable def clusterSize {V : ι → BreakpointInterval α} (C : interleavedCluster V) : ℕ :=
  C.supp.ncard

/-- For a finite chromosome, the maximum cluster size is the largest number of variants in
any one component; the empty chromosome has maximum zero. -/
noncomputable def maxClusterSize (V : ι → BreakpointInterval α) [Finite ι] : ℕ := by
  classical
  let _ := Fintype.ofFinite (interleavedCluster V)
  exact Finset.univ.sup (clusterSize (V := V))

/-- Every cluster on a finite chromosome has size at most the maximum cluster size. -/
theorem clusterSize_le_max {V : ι → BreakpointInterval α} [Finite ι] (C : interleavedCluster V) :
    clusterSize C ≤ maxClusterSize V := by
  classical
  let _ := Fintype.ofFinite (interleavedCluster V)
  exact Finset.le_sup (Finset.mem_univ C)

/-- On a nonempty finite chromosome some component attains the maximum, without any assumption
that the maximizer is unique. -/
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

/-- Relabeling all coordinates by a strictly increasing map leaves the graph on variant indices
unchanged, even if the coordinate map is not surjective. -/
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

/-- For `k` labeled joins, a placement bijectively assigns their two labeled ends to `2k`
ordered breakpoints. The chord of label `i` has the smaller and larger assigned positions
as endpoints. Uniform placements represent uniform matchings: forgetting labels and end
orientations gives the same number of representations for each matching. -/
def placedChord {k : ℕ} (σ : Fin k × Bool ≃ Fin (2 * k)) (i : Fin k) :
    BreakpointInterval (Fin (2 * k)) where
  left := min (σ (i, false)) (σ (i, true))
  right := max (σ (i, false)) (σ (i, true))
  lt := min_lt_max.mpr (σ.injective.ne (by simp))

instance {u v : BreakpointInterval α} : Decidable (Interleaved u v) := by
  unfold Interleaved
  infer_instance

instance (V : ι → BreakpointInterval α) : DecidableRel (interleavingGraph V).Adj :=
  fun _ _ => inferInstanceAs (Decidable (Interleaved _ _))

private def crossBit (a b c d : α) : ℕ :=
  if (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
     (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b) then 1 else 0

-- The three ways to pair four ordered points exhaust the possibilities. Which pairing
-- crosses depends on the order, but exactly one of them does.
private theorem three_pairings {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    crossBit a b c d + crossBit a c b d + crossBit a d c b = 1 := by
  grind (splits := 24) [crossBit]

private theorem sum_after_swap {k : ℕ} (p q : Fin k × Bool)
    (g : (Fin k × Bool ≃ Fin (2 * k)) → ℕ) :
    ∑ σ : Fin k × Bool ≃ Fin (2 * k), g ((Equiv.swap p q).trans σ) = ∑ σ, g σ := by
  let e := (Equiv.swap p q).equivCongr (Equiv.refl (Fin (2 * k)))
  simpa [e, Equiv.equivCongr] using e.sum_comp g

/-- If a nonnegative integer statistic is unchanged whenever two placements agree on all
chords except `i` and `j`, the sum of the statistic over placements where `i` crosses `j`
is one third of its total for distinct `i` and `j`. -/
theorem three_mul_weighted_crossing_sum {k : ℕ} (i j : Fin k) (hij : i ≠ j)
    (f : (Fin k × Bool ≃ Fin (2 * k)) → ℕ)
    (hf : ∀ σ τ, (∀ m, m ≠ i → m ≠ j → ∀ b, σ (m, b) = τ (m, b)) → f σ = f τ) :
    3 * (∑ σ : Fin k × Bool ≃ Fin (2 * k),
      if Interleaved (placedChord σ i) (placedChord σ j) then f σ else 0) = ∑ σ, f σ := by
  let g (σ : Fin k × Bool ≃ Fin (2 * k)) := crossBit (σ (i, false)) (σ (i, true))
    (σ (j, false)) (σ (j, true)) * f σ
  let g₂ (σ : Fin k × Bool ≃ Fin (2 * k)) := crossBit (σ (i, false)) (σ (j, false))
    (σ (i, true)) (σ (j, true)) * f σ
  let g₃ (σ : Fin k × Bool ≃ Fin (2 * k)) := crossBit (σ (i, false)) (σ (j, true))
    (σ (j, false)) (σ (i, true)) * f σ
  have hfix (σ) (b : Bool) : f ((Equiv.swap (i, true) (j, b)).trans σ) = f σ := by
    apply hf
    intro m hmi hmj c
    simp [Equiv.swap_apply_def, hmi, hmj]
  have h₂ : ∑ σ, g₂ σ = ∑ σ, g σ := by
    simpa [g, g₂, hfix, Equiv.swap_apply_def, hij, hij.symm] using
      sum_after_swap (i, true) (j, false) g
  have h₃ : ∑ σ, g₃ σ = ∑ σ, g σ := by
    simpa [g, g₃, hfix, Equiv.swap_apply_def, hij, hij.symm] using
      sum_after_swap (i, true) (j, true) g
  have hone (σ : Fin k × Bool ≃ Fin (2 * k)) : g σ + g₂ σ + g₃ σ = f σ := by
    unfold g g₂ g₃
    rw [← Nat.add_mul, ← Nat.add_mul, three_pairings, Nat.one_mul] <;>
      apply σ.injective.ne <;> simp [hij]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun σ _ => hone σ)
  simp only [Finset.sum_add_distrib, h₂, h₃] at h
  have heq (σ) : (if Interleaved (placedChord σ i) (placedChord σ j) then f σ else 0) = g σ := by
    change (if Interleaved (placedChord σ i) (placedChord σ j) then f σ else 0) =
      (if Interleaved (placedChord σ i) (placedChord σ j) then 1 else 0) * f σ
    split <;> simp
  simp_rw [heq]
  change 3 * Finset.univ.sum g = Finset.univ.sum f
  change Finset.univ.sum g + Finset.univ.sum g + Finset.univ.sum g = Finset.univ.sum f at h
  omega

/-- In a uniform bijective placement at `2k` ordered breakpoints, two distinct chord labels
interleave in exactly one third of all placements. -/
theorem three_mul_crossing_placements {k : ℕ} (i j : Fin k) (hij : i ≠ j) :
    3 * (∑ σ : Fin k × Bool ≃ Fin (2 * k),
      if Interleaved (placedChord σ i) (placedChord σ j) then 1 else 0) =
      Fintype.card (Fin k × Bool ≃ Fin (2 * k)) := by
  simpa using three_mul_weighted_crossing_sum i j hij (fun _ => 1) (by simp)

/-- In a uniform placement of `k` labeled joins, the expected number of unordered interleaved
pairs is `k.choose 2 / 3`. In denominator-free form, three times the sum of graph edge counts
over all placements equals the number of placements times the number of unordered label pairs.
This is for the whole matching, not conditional on membership in its largest component. -/
theorem three_mul_total_crossings (k : ℕ) :
    3 * (∑ σ : Fin k × Bool ≃ Fin (2 * k), (interleavingGraph (placedChord σ)).edgeFinset.card) =
      Fintype.card (Fin k × Bool ≃ Fin (2 * k)) * k.choose 2 := by
  classical
  let pairs := (⊤ : SimpleGraph (Fin k)).edgeFinset
  let edges (σ : Fin k × Bool ≃ Fin (2 * k)) := (interleavingGraph (placedChord σ)).edgeFinset
  have hcount (σ) : (edges σ).card = ∑ e ∈ pairs, if e ∈ edges σ then 1 else 0 := by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr]
    exact SimpleGraph.edgeFinset_mono le_top
  have hpair (e) (he : e ∈ pairs) :
      3 * (∑ σ, if e ∈ edges σ then 1 else 0) = Fintype.card (Fin k × Bool ≃ Fin (2 * k)) := by
    induction e using Sym2.inductionOn with
    | _ i j =>
      have hij : i ≠ j := (SimpleGraph.top_adj i j).mp (SimpleGraph.mem_edgeFinset.mp he)
      have hmem (σ) : s(i, j) ∈ edges σ ↔ Interleaved (placedChord σ i) (placedChord σ j) :=
        SimpleGraph.mem_edgeFinset.trans ((interleavingGraph (placedChord σ)).mem_edgeSet)
      rw [← three_mul_crossing_placements i j hij]
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      by_cases h : Interleaved (placedChord σ i) (placedChord σ j) <;> simp [hmem, h]
  change 3 * (∑ σ, (edges σ).card) = _
  simp_rw [hcount]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_const_nat hpair, Nat.mul_comm]
  simp only [pairs, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private abbrev Placement (k : ℕ) := Fin k × Bool ≃ Fin (2 * k)

private abbrev crossingEdges {k : ℕ} (σ : Placement k) :=
  (interleavingGraph (placedChord σ)).edgeFinset

private theorem crossing_mem {k : ℕ} (σ : Placement k) (i j : Fin k) :
    s(i, j) ∈ crossingEdges σ ↔ Interleaved (placedChord σ i) (placedChord σ j) :=
  SimpleGraph.mem_edgeFinset.trans ((interleavingGraph (placedChord σ)).mem_edgeSet)

-- Removing the two starred vertices leaves a statistic independent of their pairing;
-- at most two stars, each of size at most k, have been removed.
private theorem crossing_weight_bound {k : ℕ} (i j : Fin k) (hij : i ≠ j) :
    3 * (∑ σ : Placement k, if s(i, j) ∈ crossingEdges σ then (crossingEdges σ).card else 0) ≤
      (∑ σ : Placement k, (crossingEdges σ).card) + 2 * k * Fintype.card (Placement k) := by
  classical
  let far (σ : Placement k) := (crossingEdges σ).filter (fun e => i ∉ e ∧ j ∉ e)
  have hfar (σ : Placement k) : (far σ).card ≤ (crossingEdges σ).card := Finset.card_filter_le ..
  have hbound (σ : Placement k) : (crossingEdges σ).card ≤ (far σ).card + 2 * k := by
    let G := interleavingGraph (placedChord σ)
    have hsub : crossingEdges σ ⊆ far σ ∪ (G.incidenceFinset i ∪ G.incidenceFinset j) := by
      intro e he
      have hm : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      simp only [far, Finset.mem_union, Finset.mem_filter, he, true_and,
        SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, Set.mem_ofPred_eq, hm]
      tauto
    have hdeg (a : Fin k) : (G.incidenceFinset a).card ≤ k := by
      rw [G.card_incidenceFinset_eq_degree]
      exact (G.degree_lt_card_verts a).le.trans_eq (Fintype.card_fin k)
    have h := Finset.card_le_card hsub
    have h₁ := Finset.card_union_le (far σ) (G.incidenceFinset i ∪ G.incidenceFinset j)
    have h₂ := Finset.card_union_le (G.incidenceFinset i) (G.incidenceFinset j)
    have hi := hdeg i
    have hj := hdeg j
    omega
  have hinv (σ τ : Placement k) (h : ∀ m, m ≠ i → m ≠ j → ∀ b, σ (m, b) = τ (m, b)) :
      (far σ).card = (far τ).card := by
    congr 1
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [far, Finset.mem_filter, crossing_mem, Sym2.mem_iff, not_or]
      by_cases ha : i = a ∨ j = a <;> by_cases hb : i = b ∨ j = b
      all_goals try tauto
      obtain ⟨hai, haj⟩ := not_or.mp ha
      obtain ⟨hbi, hbj⟩ := not_or.mp hb
      simp only [Interleaved, placedChord, h a (Ne.symm hai) (Ne.symm haj),
        h b (Ne.symm hbi) (Ne.symm hbj)]
  let bit (σ : Placement k) := Interleaved (placedChord σ i) (placedChord σ j)
  have hp (σ : Placement k) : (if bit σ then (crossingEdges σ).card else 0) ≤
      (if bit σ then (far σ).card else 0) + 2 * k * (if bit σ then 1 else 0) := by
    by_cases hh : bit σ <;> simp [hh, hbound]
  have hs := Nat.mul_le_mul_left 3 (Finset.sum_le_sum (s := Finset.univ) (fun σ _ => hp σ))
  have hw := three_mul_weighted_crossing_sum i j hij (fun σ => (far σ).card) hinv
  have hc := three_mul_crossing_placements i j hij
  change 3 * (∑ σ, if bit σ then (far σ).card else 0) = _ at hw
  change 3 * (∑ σ, if bit σ then 1 else 0) = _ at hc
  have hf := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => hfar σ)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Nat.mul_add, hw, Nat.mul_left_comm 3, hc] at hs
  simp_rw [crossing_mem]
  exact hs.trans (Nat.add_le_add_right hf _)

private theorem second_moment_bound (k : ℕ) :
    3 * (∑ σ : Placement k, (crossingEdges σ).card ^ 2) ≤ k.choose 2 *
      ((∑ σ : Placement k, (crossingEdges σ).card) + 2 * k * Fintype.card (Placement k)) := by
  classical
  let pairs := (⊤ : SimpleGraph (Fin k)).edgeFinset
  let X (σ : Placement k) := (crossingEdges σ).card
  have hsquare (σ : Placement k) : X σ ^ 2 =
      ∑ e ∈ pairs, if e ∈ crossingEdges σ then X σ else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (SimpleGraph.edgeFinset_mono le_top)]
    exact (sq (X σ)).trans (nsmul_eq_mul _ _).symm
  have hpair (e) (he : e ∈ pairs) : 3 * (∑ σ, if e ∈ crossingEdges σ then X σ else 0) ≤
      (∑ σ, X σ) + 2 * k * Fintype.card (Placement k) := by
    induction e using Sym2.inductionOn with
    | _ i j =>
      exact crossing_weight_bound i j
        ((SimpleGraph.top_adj i j).mp (SimpleGraph.mem_edgeFinset.mp he))
  change 3 * (∑ σ, X σ ^ 2) ≤ _
  simp_rw [hsquare]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hp : pairs.card = k.choose 2 := by
    simp only [pairs, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hp] using Finset.sum_le_sum hpair

-- A pointwise form of the one-sided second-moment estimate, using only natural numbers.
private theorem small_count_penalty (x m : ℕ) :
    24 * m * x + (if 6 * x ≤ m then m ^ 2 else 0) ≤ 36 * x ^ 2 + 4 * m ^ 2 := by
  split
  · rename_i hx
    have h₁ : (0 : ℤ) ≤ (m : ℤ) - 6 * x := by omega
    have h₂ : (0 : ℤ) ≤ 3 * (m : ℤ) - 6 * x := by omega
    zify
    nlinarith [mul_nonneg h₁ h₂]
  · zify
    nlinarith [sq_nonneg ((6 : ℤ) * x - 2 * m)]

/-- For `k ≥ 2` uniformly paired chords, the fraction of placements with at most half the
mean number of crossings (at most `choose k 2 / 6`) is at most `24 k / choose k 2`, hence
tends to zero. The bound counts all placements, without conditioning on a selected cluster. -/
theorem few_crossings_bound (k : ℕ) (hk : 2 ≤ k) :
    k.choose 2 * (Finset.univ.filter (fun σ : Fin k × Bool ≃ Fin (2 * k) =>
      6 * (interleavingGraph (placedChord σ)).edgeFinset.card ≤ k.choose 2)).card ≤
      24 * k * Fintype.card (Fin k × Bool ≃ Fin (2 * k)) := by
  classical
  let X (σ : Placement k) := (crossingEdges σ).card
  let m := k.choose 2
  let n := Fintype.card (Placement k)
  let bad := Finset.univ.filter (fun σ : Placement k => 6 * X σ ≤ m)
  have hm : 0 < m := Nat.choose_pos hk
  have h₁ : 3 * (∑ σ, X σ) = n * m := three_mul_total_crossings k
  have h₂ : 3 * (∑ σ, X σ ^ 2) ≤ m * ((∑ σ, X σ) + 2 * k * n) := second_moment_bound k
  have h₃ := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => small_count_penalty (X σ) m)
  have heq : (∑ σ, if 6 * X σ ≤ m then m ^ 2 else 0) = bad.card * m ^ 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, heq, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id] at h₃
  change 24 * m * (∑ σ, X σ) + bad.card * m ^ 2 ≤ 36 * (∑ σ, X σ ^ 2) + 4 * (n * m ^ 2) at h₃
  have h₄ : 36 * (∑ σ, X σ ^ 2) ≤ 12 * m * ((∑ σ, X σ) + 2 * k * n) := by
    linarith [Nat.mul_le_mul_left 12 h₂, Nat.mul_assoc 12 m ((∑ σ, X σ) + 2 * k * n)]
  apply Nat.le_of_mul_le_mul_left (c := m) _ hm
  change m * (m * bad.card) ≤ m * (24 * k * n)
  nlinarith only [h₃, h₄, congrArg (fun z => m * z) h₁]

end Cslib.Bioinformatics.Genomics.InterleavedBreakpoints
