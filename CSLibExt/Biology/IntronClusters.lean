/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.IntronQuantification
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Intron clusters and their quantification from split reads

Qualifying split reads determine the observed introns and their pooled counts. The theorem
combines junction-sharing components, simultaneous threshold filtering, bounded stabilization,
and sample quantification, including positive-total and zero-total rows, for one overlap group
on one strand.

Source: Y. I. Li et al., "Annotation-free quantification of RNA splicing using LeafCutter",
Nature Genetics 50 (2018), 151–158, Figure 1 and Online Methods, "Identifying alternatively
excised introns", https://doi.org/10.1038/s41588-017-0004-9.
-/

@[expose] public section

namespace WantedExt.Biology.IntronClustersWanted

open Cslib.Bioinformatics.IntronClusters

/-- Counts of split-read alignments supporting a donor–acceptor pair with an exon overhang of
at least `minOverhang` on each side (equality allowed). Each sample supplies a finite set of
distinct read alignments. -/
def splitReadCounts {Read Sample Site : Type*} [DecidableEq Site]
    (alignments : Sample → Finset Read) (intron : Read → Site × Site)
    (leftOverhang rightOverhang : Read → ℕ) (minOverhang : ℕ) :
    Sample → Site × Site → ℕ :=
  fun i j ↦ ((alignments i).filter fun r ↦
    minOverhang ≤ leftOverhang r ∧ minOverhang ≤ rightOverhang r ∧ intron r = j).card

/-- **Intron clusters and their quantification from split reads.** Work in one already chosen
overlap group on one strand. `hoverlap` requires connectivity through overlapping closed
genomic intervals, using the smaller and larger endpoint even on the reverse strand.
`intron r` is the ordered donor–acceptor pair of a split-read
alignment; `hstrand` fixes its strand. `hobserved` says that `s` contains exactly the distinct
introns supported by reads meeting the minimum exon overhang on both sides. Finite alignment
sets and finitely many samples express the finite observed data needed for pooled sums and
terminating deletion rounds; the site type need not be finite. The input set `s` is then exactly
the set of introns with a positive pooled split-read count.

For every finite intron set, edges join distinct introns with equal donors or equal acceptors,
and an intron belongs to a component's label set exactly when it is in the input set and its
vertex maps to that connected component. Clusters are exactly the connected components
containing at least two vertices. In every round, pool counts over
samples, remove introns below either threshold against the cluster total before deletion,
rebuild the graph, and discard singleton components. Repeat until the intron set is unchanged:
this happens within `#s` rounds, and every later round leaves the final set unchanged.
The default thresholds are 30 reads and 1/1000 of the pooled cluster total, with equality kept.

For every final cluster and every sample, keep the original count vector and its sum.
Proportions are the counts divided by that sample's cluster total only when it is positive.
A zero-total sample keeps its all-zero count vector and has no proportion vector.

The source's own version uses split reads with at least 6 nt in each exon and thresholds of 30
reads and 0.1% (Li et al. 2018, Online Methods).

Source: Y. I. Li et al., "Annotation-free quantification of RNA splicing using LeafCutter",
Nature Genetics 50 (2018), 151–158, Figure 1 and Online Methods, "Identifying alternatively
excised introns", https://doi.org/10.1038/s41588-017-0004-9. -/
public theorem intronClusters_from_splitReads
    {Read Sample Site : Type*} [LinearOrder Site] [Fintype Sample]
    (alignments : Sample → Finset Read) (intron : Read → Site × Site)
    (readStrand : Read → Bool) (strand : Bool)
    (hstrand : ∀ i r, r ∈ alignments i → readStrand r = strand)
    (leftOverhang rightOverhang : Read → ℕ) (minOverhang : ℕ)
    (s : Finset (Site × Site))
    (hobserved : ∀ j, j ∈ s ↔ ∃ i r, r ∈ alignments i ∧
      minOverhang ≤ leftOverhang r ∧ minOverhang ≤ rightOverhang r ∧ intron r = j)
    (hoverlap : (SimpleGraph.fromRel fun u v : s ↦
      (Set.Icc (min u.val.1 u.val.2) (max u.val.1 u.val.2) ∩
        Set.Icc (min v.val.1 v.val.2) (max v.val.1 v.val.2)).Nonempty).Preconnected)
    (t : Thresholds) :
    let y := splitReadCounts alignments intron leftOverhang rightOverhang minOverhang
    let pooled := fun j ↦ ∑ i, y i j
    let final := filterIntrons t pooled s.card s
    (∀ j, j ∈ s ↔ 0 < pooled j) ∧
    (∀ (S : Finset (Site × Site)) (u v : S),
      (junctionGraph (S : Set (Site × Site))).Adj u v ↔
        u ≠ v ∧ (u.val.1 = v.val.1 ∨ u.val.2 = v.val.2)) ∧
    (∀ (S : Finset (Site × Site))
      (C : (junctionGraph (S : Set (Site × Site))).ConnectedComponent) (j : Site × Site),
      j ∈ componentIntrons (s := S) C ↔
        ∃ h : j ∈ S, (junctionGraph (S : Set (Site × Site))).connectedComponentMk ⟨j, h⟩ = C) ∧
    (∀ (S B : Finset (Site × Site)), B ∈ clusterIntrons S ↔
      ∃ C : (junctionGraph (S : Set (Site × Site))).ConnectedComponent,
        C.supp.Nontrivial ∧ componentIntrons (s := S) C = B) ∧
    (({} : Thresholds).minReads = 30 ∧ ({} : Thresholds).minFraction = 1 / 1000) ∧
    (∀ S : Finset (Site × Site),
      let kept := (clusterIntrons S).biUnion fun B ↦ B.filter fun j ↦
        t.minReads ≤ pooled j ∧
          t.minFraction * (∑ k ∈ B, pooled k : ℕ) ≤ (pooled j : ℚ≥0)
      filterRound t pooled S = (clusterIntrons kept).biUnion id) ∧
    (∃ n ≤ s.card, final = (filterRound t pooled)^[n] s ∧
      filterRound t pooled final = final ∧
      ∀ m ≥ n, (filterRound t pooled)^[m] s = final) ∧
    (∀ B : Finset (Site × Site), B ∈ filteredClusters t y s ↔
      ∃ C : (junctionGraph (final : Set (Site × Site))).ConnectedComponent,
        C.supp.Nontrivial ∧ componentIntrons (s := final) C = B) ∧
    (∀ (B : filteredClusters t y s) (i : Sample),
      let row := quantify t y s B i
      (∀ j : B.val, row.count j = y i j.val) ∧
      row.total = ∑ j : B.val, y i j.val ∧
      (row.proportions = none ↔ row.total = 0) ∧
      (0 < row.total → row.proportions =
        some (fun j : B.val ↦ (y i j.val : ℚ≥0) / row.total)) ∧
      (row.total = 0 → ∀ j : B.val, row.count j = 0))
    := by
  classical
  have _ := hstrand
  have _ := hoverlap
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [hobserved j]
    simp only [splitReadCounts, Finset.sum_pos_iff, Finset.mem_univ, true_and,
      Finset.card_pos, Finset.nonempty_def, Finset.mem_filter]
  · intro S u v
    rfl
  · intro S C j
    constructor
    · intro hj
      have h : j ∈ S := Finset.property_of_mem_map_subtype _ hj
      exact ⟨h, (SimpleGraph.ConnectedComponent.mem_supp_iff C ⟨j, h⟩).mp
        ((mem_componentIntrons_iff C ⟨j, h⟩).mp hj)⟩
    · rintro ⟨h, hC⟩
      exact (mem_componentIntrons_iff C ⟨j, h⟩).mpr
        ((SimpleGraph.ConnectedComponent.mem_supp_iff C ⟨j, h⟩).mpr hC)
  · intro S B
    exact mem_clusterIntrons_iff
  · intro S
    rfl
  · obtain ⟨n, hn, h⟩ := filterRound_stabilises t
      (fun j ↦ ∑ i, splitReadCounts alignments intron leftOverhang rightOverhang minOverhang i j) s
    have hf := (filterIntrons_eq_iterate t _ s.card s).trans (h s.card hn)
    exact ⟨n, hn, hf, filterRound_filterIntrons t _ s,
      fun m hm ↦ (h m hm).trans hf.symm⟩
  · intro B
    exact mem_clusterIntrons_iff
  · intro B i
    refine ⟨fun _ ↦ rfl, rfl, ?_, ?_, ?_⟩
    · simp [SampleCounts.proportions]
    · intro h
      rw [SampleCounts.proportions, ite_eq_right (Nat.ne_of_gt h)]
      rfl
    · intro h j
      exact (Finset.sum_eq_zero_iff.mp h) j (Finset.mem_univ j)

end WantedExt.Biology.IntronClustersWanted
