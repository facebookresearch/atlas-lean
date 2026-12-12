/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Filtering.QGramLemma
public import CSLibExt.Bioinformatics.Sketching.MinHashSignature
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hamming-shifting graphs and multi-minimizer edge detection

An edge has a witnessing alignment, not necessarily a unique one. Its distance threshold counts
an offset base once, just as it counts a substitution once. The compression weight is different.
A pigeonhole argument gives an exact common substring; it does not force a shared extreme key.
The indexing probability describes becoming a candidate in a shared block, not necessarily being
compared by the subsequent bounded search or retained in a spanning forest.

Sources: Y. Liu and J. Li, *Hamming-shifting graph of genomic short reads: Efficient construction
and its application for compression*, PLOS Computational Biology 17 (2021), e1009229,
<https://doi.org/10.1371/journal.pcbi.1009229>.
-/

@[expose] public section

namespace Domains.Biology.Bioinformatics.HammingShiftingMinimizers

open Finset MeasureTheory ProbabilityTheory
open Cslib.Bioinformatics.Filtering.QGramLemma Cslib.Bioinformatics.Sketching.MinHash

variable {α U Ω : Type*} {L k n : ℕ}

/-- For two reads of length `L` over an alphabet with decidable equality and a right offset `s < L`,
return the overlap coordinates `j < L - s` at which `x[s+j] ≠ y[j]`. Each coordinate labels the
substitution by the corresponding pair of bases; the reads stay available at the endpoints.
Sources: Liu and Li (2021), Introduction, definition of the HaS graph,
doi:10.1371/journal.pcbi.1009229. -/
def mismatchSites [DecidableEq α] (x y : Fin L → α) (s : Fin L) : Finset (Fin (L - s.val)) :=
  univ.filter fun j => x ⟨s.val + j.val, by omega⟩ ≠ y ⟨j.val, by omega⟩

/-- For equal-length reads over an alphabet with decidable equality and an offset `s < L`,
the directed alignment distance is `s` plus the number of mismatches in the overlap of the
suffix of the first read with the prefix of the second. At offset zero this counts substitutions.
Sources: Liu and Li (2021), Introduction,
doi:10.1371/journal.pcbi.1009229. -/
def shiftDistance [DecidableEq α] (x y : Fin L → α) (s : Fin L) : ℕ :=
  s.val + (mismatchSites x y s).card

/-- For equal-length reads over an alphabet with decidable equality and offset `s < L`, the
compression weight of this alignment is `3m + s`, with `m` substitutions in its overlap.
Sources: Liu and Li (2021), Materials and methods, Overview,
doi:10.1371/journal.pcbi.1009229. -/
def compressionWeight [DecidableEq α] (x y : Fin L → α) (s : Fin L) : ℕ :=
  3 * (mismatchSites x y s).card + s.val

/-- An oriented alignment label consists of the reference read of length `L`, its shift `s < L`,
the removed prefix and appended suffix, and the overlap substitutions `(position, old, new)`.
The other endpoint is the target. The data produced by `alignmentLabel` refer to overlap-relative
zero-based positions.
Sources: Liu and Li (2021), Introduction, Fig. 1 and Overview, doi:10.1371/journal.pcbi.1009229. -/
structure AlignmentLabel (α : Type*) (L : ℕ) where
  reference : Fin L → α
  offset : Fin L
  removed : List α
  appended : List α
  substitutions : Finset (ℕ × α × α)
  deriving DecidableEq

/-- For length-`L` reads with decidable symbol equality and `s < L`, describe the alignment
from `x` to `y` by removing the first `s` bases of `x`, substituting exactly its mismatching
overlap bases, and appending the final `s` bases of `y`.
Sources: Liu and Li (2021), Introduction and Fig. 1, doi:10.1371/journal.pcbi.1009229. -/
def alignmentLabel [DecidableEq α] (x y : Fin L → α) (s : Fin L) : AlignmentLabel α L where
  reference := x
  offset := s
  removed := List.ofFn fun j : Fin s.val => x ⟨j.val, by omega⟩
  appended := List.ofFn fun j : Fin s.val => y ⟨L - s.val + j.val, by omega⟩
  substitutions := (mismatchSites x y s).map
    ⟨fun j => (j.val, x ⟨s.val + j.val, by omega⟩, y ⟨j.val, by omega⟩),
      fun _ _ h => Fin.ext (congrArg Prod.fst h)⟩

/-- An oriented alignment label with offset `s` and `m` substitution triples has compression
weight `3m+s`.
Sources: Liu and Li (2021), Overview, doi:10.1371/journal.pcbi.1009229. -/
def AlignmentLabel.weight (a : AlignmentLabel α L) : ℕ := 3 * a.substitutions.card + a.offset.val

/-- For two equal-length reads with decidable symbol equality and a fitting offset, the weight
computed from the actual substitution labels equals the compression weight of the alignment.
Sources: Liu and Li (2021), Overview, doi:10.1371/journal.pcbi.1009229. -/
theorem weight_alignmentLabel [DecidableEq α] (x y : Fin L → α) (s : Fin L) :
    (alignmentLabel x y s).weight = compressionWeight x y s := by
  simp [AlignmentLabel.weight, alignmentLabel, compressionWeight]

/-- For length-`L` reads with decidable symbol equality, take the labels from `x` to `y` of
all offsets `s < L` for which the shift distance is at most the natural threshold `d`.
Sources: Liu and Li (2021), Introduction and Overview, doi:10.1371/journal.pcbi.1009229. -/
def qualifyingLabels [DecidableEq α] (d : ℕ) (x y : Fin L → α) : Finset (AlignmentLabel α L) :=
  (univ.filter fun s => shiftDistance x y s ≤ d).image (alignmentLabel x y)

/-- A labeled read graph is a simple graph on the distinct reads in a multiset `R` of
length-`L` reads, together with a multiplicity at each vertex and a set of oriented alignment
labels at each unordered pair. Adjacency is equivalent to the label set being nonempty.
Sources: Liu and Li (2021), Introduction, doi:10.1371/journal.pcbi.1009229;
retaining all alignment witnesses is the representation used here. -/
structure LabeledReadGraph (R : Multiset (Fin L → α)) extends SimpleGraph {x // x ∈ R} where
  multiplicity : {x // x ∈ R} → ℕ
  labels : {x // x ∈ R} → {x // x ∈ R} → Finset (AlignmentLabel α L)
  labels_comm : ∀ x y, labels x y = labels y x
  adj_iff_labels : ∀ x y, Adj x y ↔ (labels x y).Nonempty

/-- On an edge of a labeled graph of length-`L` reads, return the smallest compression weight
of any of its qualifying alignment labels. No weight is assigned to a nonedge.
Sources: Liu and Li (2021), Overview and Construction of minimum spanning forests,
doi:10.1371/journal.pcbi.1009229; taking the minimum collapses parallel alignment choices. -/
def LabeledReadGraph.edgeWeight {R : Multiset (Fin L → α)} (G : LabeledReadGraph R)
    (x y : {r // r ∈ R}) (h : G.Adj x y) : ℕ :=
  ((G.labels x y).image AlignmentLabel.weight).min' (((G.adj_iff_labels x y).mp h).image _)

/-- For an adjacent pair of vertices in a labeled read graph, the edge weight occurs as a
qualifying label weight and is at most every such weight.
Sources: Liu and Li (2021), Overview and Construction of minimum spanning forests,
doi:10.1371/journal.pcbi.1009229; the minimum characterization is derived here. -/
theorem LabeledReadGraph.isLeast_edgeWeight {R : Multiset (Fin L → α)} (G : LabeledReadGraph R)
    (x y : {r // r ∈ R}) (h : G.Adj x y) :
    IsLeast (↑((G.labels x y).image AlignmentLabel.weight) : Set ℕ) (G.edgeWeight x y h) :=
  Finset.isLeast_min' _ _

/-- For a multiset `R` of reads of length `L` over an alphabet with decidable equality and a
natural distance threshold `d`, use each distinct read as a vertex labeled by its multiplicity.
A pair of distinct vertices carries every oriented label with offset plus mismatches at most `d`;
these are precisely the adjacent pairs. A single compression weight uses their lightest label.
Sources: Liu and Li (2021), Introduction, Overview and Construction of minimum spanning forests,
doi:10.1371/journal.pcbi.1009229. -/
def hammingShiftingGraph [DecidableEq α] (R : Multiset (Fin L → α)) (d : ℕ) :
    LabeledReadGraph R where
  Adj x y := x ≠ y ∧ ∃ s, shiftDistance x.val y.val s ≤ d ∨ shiftDistance y.val x.val s ≤ d
  symm := ⟨fun _ _ ⟨h, s, hs⟩ => ⟨h.symm, s, hs.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
  multiplicity x := R.count x.val
  labels x y := if x = y then ∅ else
    qualifyingLabels d x.val y.val ∪ qualifyingLabels d y.val x.val
  labels_comm x y := by
    by_cases h : x = y
    · subst y; rfl
    · have h' : y ≠ x := fun he => h he.symm
      simp only [h, h', ite_false, union_comm]
  adj_iff_labels x y := by
    by_cases h : x = y
    · subst y; simp
    · simp only [h, ne_eq, not_false_eq_true, true_and, ite_false, union_nonempty, qualifyingLabels,
        image_nonempty, filter_nonempty_iff, mem_univ]
      grind

/-- For any reads of the same positive length `L` over an alphabet with decidable equality,
allowing no displacement gives exactly their ordinary Hamming distance.
Sources: Liu and Li (2021), Introduction,
doi:10.1371/journal.pcbi.1009229. -/
theorem shiftDistance_zero [DecidableEq α] (x y : Fin L → α) (hL : 0 < L) :
    shiftDistance x y ⟨0, hL⟩ = hammingDist x y := by
  simp [shiftDistance, mismatchSites, hammingDist]

private theorem matching_window [DecidableEq α] {x y : Fin L → α} {s : Fin L} {d : ℕ}
    (hcost : shiftDistance x y s ≤ d) (hk : 0 < k) (hfit : (d + 1) * k ≤ L) :
    ∃ (i j : Fin (L + 1 - k)), qGram x k i = qGram y k j := by
  let a (j : Fin (L - s.val)) := x ⟨s.val + j.val, by omega⟩
  let b (j : Fin (L - s.val)) := y ⟨j.val, by omega⟩
  have hd : s.val + hammingDist a b ≤ d := hcost
  have hm := Nat.mul_le_mul_right k hd
  rw [Nat.add_mul] at hm
  rw [Nat.add_mul, Nat.one_mul] at hfit
  have hs : s.val ≤ s.val * k := Nat.le_mul_of_pos_right _ hk
  have hw : k ≤ L - s.val := by omega
  obtain ⟨i, hi⟩ := exists_qGram_eq_of_mul_lt hw
    (show hammingDist a b * k < L - s.val - k + 1 by omega) (le_refl (hammingDist a b))
  refine ⟨⟨s.val + i.val, by omega⟩, ⟨i.val, by omega⟩, ?_⟩
  funext j
  simpa only [qGram, a, b, Nat.add_assoc] using congrFun hi j

/-- For a multiset of equal-length reads over an alphabet with decidable equality, suppose two
vertices are adjacent at distance threshold `d`, `0 < k`, and `(d + 1)k ≤ L`. Then some length-`k`
window of the first read equals a window of the second. No extremal-key condition is imposed.
Sources: Liu and Li (2021), Introduction,
doi:10.1371/journal.pcbi.1009229, for the graph;
the shifted pigeonhole bound is derived here from the positional q-gram lemma. -/
theorem edge_shares_window [DecidableEq α] {R : Multiset (Fin L → α)} {d : ℕ}
    {x y : {r // r ∈ R}} (hedge : (hammingShiftingGraph R d).Adj x y) (hk : 0 < k)
    (hfit : (d + 1) * k ≤ L) : ∃ i j, qGram x.val k i = qGram y.val k j := by
  obtain ⟨_, s, h | h⟩ := hedge
  · exact matching_window h hk hfit
  · obtain ⟨i, j, hij⟩ := matching_window h hk hfit
    exact ⟨j, i, hij.symm⟩

/-- Given a read of length `L`, a width `k` and an injective encoding of `k`-mers into a type
with decidable equality, take the set of codes of all its length-`k` windows. Repetitions count
once. For `k > L` the set is empty; `k = 0` gives the code of the empty word.
Sources: Liu and Li (2021), Definitions of minimizers and maximizers,
doi:10.1371/journal.pcbi.1009229. -/
def readKeys [DecidableEq U] (code : (Fin k → α) ↪ U) (x : Fin L → α) : Finset U :=
  univ.image fun i => code (qGram x k i)

/-- For a width `k ≤ L`, an injective encoding into a key type with decidable equality and any
length-`L` read, its set of keys is nonempty: the window starting at zero contributes a key.
Sources: Liu and Li (2021), Definitions of minimizers and maximizers,
doi:10.1371/journal.pcbi.1009229; immediate consequence of the definition. -/
theorem keys_nonempty [DecidableEq U] (code : (Fin k → α) ↪ U) (x : Fin L → α)
    (hk : k ≤ L) : (readKeys code x).Nonempty :=
  ⟨_, mem_image_of_mem _ (mem_univ (⟨0, by omega⟩ : Fin (L + 1 - k)))⟩

/-- For `k ≤ L`, an injective `k`-mer encoding into a linearly ordered type and a permutation `π`
of its keys, bucket a read by the occurring key whose image under `π` is least. Tied occurrences
of a word give the same key. Reversing the key order gives the maximizer rule.
Sources: Liu and Li (2021), Definitions of minimizers and maximizers,
doi:10.1371/journal.pcbi.1009229. -/
def bucketKey [LinearOrder U] (code : (Fin k → α) ↪ U) (π : Equiv.Perm U) (hk : k ≤ L)
    (x : Fin L → α) : U := minHashElem π _ (keys_nonempty code x hk)

/-- For reads of the same length, a fitting width, an injective encoding into linearly ordered
keys and the same key order in both reads, the bucket keys agree iff each occurs in the other
read. This characterizes a shared minimizer, not merely a shared word.
Sources: Liu and Li (2021), Definitions of minimizers and maximizers,
doi:10.1371/journal.pcbi.1009229;
the equivalence is derived here. -/
theorem bucketKey_eq_iff [LinearOrder U] (code : (Fin k → α) ↪ U) (π : Equiv.Perm U)
    (hk : k ≤ L) (x y : Fin L → α) : bucketKey code π hk x = bucketKey code π hk y ↔
      bucketKey code π hk x ∈ readKeys code y ∧ bucketKey code π hk y ∈ readKeys code x := by
  constructor
  · intro h
    constructor
    · rw [h]
      exact minHashElem_mem π _
    · rw [← h]
      exact minHashElem_mem π _
  · rintro ⟨hx, hy⟩
    exact π.injective (le_antisymm (apply_minHashElem_le π (keys_nonempty code x hk) hy)
      (apply_minHashElem_le π (keys_nonempty code y hk) hx))

/-- If two equal-length reads have the same bucket key for a fitting width `k`, under one
permutation of a linearly ordered space of injective word codes, they share an actual length-`k`
substring, with an occurrence in each read.
Sources: Liu and Li (2021), Efficient detection of weight-lightest edges,
doi:10.1371/journal.pcbi.1009229. -/
theorem bucketKey_eq_implies_shared_window [LinearOrder U] {code : (Fin k → α) ↪ U}
    {π : Equiv.Perm U} {hk : k ≤ L} {x y : Fin L → α}
    (h : bucketKey code π hk x = bucketKey code π hk y) : ∃ i j, qGram x k i = qGram y k j := by
  have hx : bucketKey code π hk x ∈ readKeys code x := minHashElem_mem _ _
  have hy := ((bucketKey_eq_iff code π hk x y).1 h).1
  obtain ⟨i, _, hi⟩ := mem_image.mp hx
  obtain ⟨j, _, hj⟩ := mem_image.mp hy
  exact ⟨i, j, code.injective (hi.trans hj.symm)⟩

/-- For equal-length reads with decidable symbol equality and offset `s < L`, the starts of all
aligned length-`k` windows wholly in the overlap that contain no mismatching site. These count
aligned occurrences, not distinct word values or matches at other offsets.
Sources: Liu and Li (2021), Corollary 1, doi:10.1371/journal.pcbi.1009229. -/
def matchingStarts [DecidableEq α] (x y : Fin L → α) (s : Fin L) (k : ℕ) : Finset ℕ :=
  (range (L + 1 - (s.val + k))).filter fun i =>
    ∀ j ∈ mismatchSites x y s, j.val < i ∨ i + k ≤ j.val

/-- For reads of length `L` over an alphabet with decidable equality and a fixed offset `s < L`,
the fraction of all length-`k` windows of one read that survive unchanged at aligned positions
is `|matchingStarts| / (L+1-k)`. The fraction is zero for an oversized width (zero denominator).
Sources: Liu and Li (2021), common-window count before Corollary 1,
doi:10.1371/journal.pcbi.1009229. -/
noncomputable def alignedFraction [DecidableEq α] (x y : Fin L → α) (s : Fin L) (k : ℕ) : ℝ :=
  ((matchingStarts x y s k).card : ℝ) / (L + 1 - k : ℕ)

/-- For two length-`L` reads with decidable symbol equality, an offset `s < L` and any width `k`,
let `t` count the overlap windows containing a mismatch. The aligned fraction is
`(N - (s+t))/N`, where `N=L+1-k`; all subtractions of counts are truncated at zero.
Sources: Liu and Li (2021), count preceding Corollary 1, doi:10.1371/journal.pcbi.1009229. -/
theorem alignedFraction_eq [DecidableEq α] (x y : Fin L → α) (s : Fin L) (k : ℕ) :
    let N := L + 1 - k
    let t := (range (L + 1 - (s.val + k)) \ matchingStarts x y s k).card
    alignedFraction x y s k = ((N - (s.val + t) : ℕ) : ℝ) / N := by
  have hs : matchingStarts x y s k ⊆ range (L + 1 - (s.val + k)) := filter_subset _ _
  have hc := card_le_card hs
  simp only [card_range] at hc
  dsimp only [alignedFraction]
  rw [card_sdiff_of_subset hs, card_range]
  congr 2
  omega

/-- For two equal-length reads over an alphabet with decidable equality and a fixed offset less
than their length, the fraction of aligned unchanged windows among all windows is nonincreasing
with the word length (including width zero and oversized widths).
Sources: Liu and Li (2021), discussion after Corollary 1, doi:10.1371/journal.pcbi.1009229;
the non-strict inequality is derived here by shortening matching windows at either end. -/
theorem alignedFraction_antitone [DecidableEq α] (x y : Fin L → α) (s : Fin L) :
    Antitone (alignedFraction x y s) := by
  apply antitone_nat_of_succ_le
  intro k
  let A := matchingStarts x y s k
  let B := matchingStarts x y s (k + 1)
  let N := L + 1 - (k + 1)
  change (B.card : ℝ) / N ≤ (A.card : ℝ) / (L + 1 - k : ℕ)
  rcases B.eq_empty_or_nonempty with hempty | hB
  · rw [hempty, card_empty, Nat.cast_zero, zero_div]
    positivity
  have ends {i} (hi : i ∈ B) : i ∈ A ∧ i + 1 ∈ A := by
    simp only [A, B, matchingStarts, mem_filter, mem_range] at hi ⊢
    obtain ⟨hi, hj⟩ := hi
    constructor <;> refine ⟨by omega, fun j h => ?_⟩ <;> specialize hj j h <;> omega
  have hsub : B ⊆ A := fun _ hi => (ends hi).1
  have hlt : B.card < A.card := by
    by_contra! h
    have heq := eq_of_subset_of_card_le hsub h
    have hlast := (ends (B.max'_mem hB)).2
    rw [← heq] at hlast
    have := B.le_max' _ hlast
    omega
  have hcap : B.card ≤ N := by
    have h := card_le_card (show B ⊆ range (L + 1 - (s.val + (k + 1))) from filter_subset _ _)
    simp only [card_range] at h
    dsimp [N]
    omega
  have hN : 0 < N := lt_of_lt_of_le (card_pos.mpr hB) hcap
  have hold : L + 1 - k = N + 1 := by dsimp [N] at *; omega
  rw [hold, div_le_div_iff₀ (by exact_mod_cast hN) (by positivity)]
  exact_mod_cast (calc B.card * (N + 1) = B.card * N + B.card := by rw [Nat.mul_succ]
    _ ≤ B.card * N + N := Nat.add_le_add_left hcap _
    _ = (B.card + 1) * N := (Nat.succ_mul _ _).symm
    _ ≤ A.card * N := Nat.mul_le_mul_right _ hlt)

private theorem aligned_window_iff [DecidableEq α] {x y : Fin L → α} {s : Fin L}
    {i j : Fin (L + 1 - k)} (hal : i.val = s.val + j.val) :
    qGram x k i = qGram y k j ↔ j.val ∈ matchingStarts x y s k := by
  simp only [matchingStarts, mem_filter, mem_range]
  constructor
  · intro he
    refine ⟨by omega, fun m hm => ?_⟩
    by_contra! h
    let v : Fin k := ⟨m.val - j.val, by omega⟩
    have hj : j.val + v.val = m.val := by dsimp [v]; omega
    have hi : i.val + v.val = s.val + m.val := by omega
    have hv := congrFun he v
    exact (mem_filter.mp hm).2 (by simpa only [qGram, hi, hj] using hv)
  · rintro ⟨hj, hw⟩
    funext v
    let m : Fin (L - s.val) := ⟨j.val + v.val, by omega⟩
    have hg : m ∉ mismatchSites x y s := by
      intro hm
      have hh := hw m hm
      dsimp [m] at hh
      omega
    have he : x ⟨s.val + m.val, by omega⟩ = y ⟨m.val, by omega⟩ := by
      simpa [mismatchSites] using hg
    simpa only [qGram, m, hal, Nat.add_assoc] using he

private theorem shared_key_count [DecidableEq α] [DecidableEq U]
    (code : (Fin k → α) ↪ U) (x y : Fin L → α) (s : Fin L)
    (hy : Function.Injective (qGram y k)) (hal : ∀ i j, qGram x k i = qGram y k j →
      i.val = s.val + j.val) :
    (readKeys code x ∩ readKeys code y).card = (matchingStarts x y s k).card := by
  have fits {b} (hb : b ∈ matchingStarts x y s k) : b < L + 1 - (s.val + k) :=
    mem_range.mp (mem_filter.mp hb).1
  let idx (b : ℕ) (hb : b ∈ matchingStarts x y s k) : Fin (L + 1 - k) :=
    ⟨b, by have := fits hb; omega⟩
  symm
  apply card_bij (fun b hb => code (qGram y k (idx b hb)))
  · intro b hb
    let i : Fin (L + 1 - k) := ⟨s.val + b, by have := fits hb; omega⟩
    have he : qGram x k i = qGram y k (idx b hb) := (aligned_window_iff (s := s) rfl).2 hb
    exact mem_inter.mpr ⟨mem_image.mpr ⟨i, mem_univ _, congrArg code he⟩,
      mem_image_of_mem _ (mem_univ (idx b hb))⟩
  · intro a ha b hb hab
    exact congrArg Fin.val (hy (code.injective hab))
  · intro z hz
    obtain ⟨hu, hv⟩ := mem_inter.mp hz
    obtain ⟨i, _, hi⟩ := mem_image.mp hu
    obtain ⟨j, _, hj⟩ := mem_image.mp hv
    have he := code.injective (hi.trans hj.symm)
    have hj' := (aligned_window_iff (hal i j he)).1 he
    exact ⟨j.val, hj', hj⟩

private theorem uniform_key_mem [LinearOrder U] [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → U} {A : Finset U} (B : Finset U)
    (hu : HasLaw X (uniformOn (A : Set U)) μ) :
    μ.real {ω | X ω ∈ B} = ((A ∩ B).card : ℝ) / A.card := by
  rw [hu.measureReal_eq (p := fun z => z ∈ B) B.measurableSet]
  change (uniformOn (A : Set U)).real (B : Set U) = _
  rw [measureReal_def, uniformOn_apply_finset, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- For two length-`L` reads with decidable symbol equality, fitting width `k`, offset `s < L`
(first read shifted past `s` letters), and injective word codes in a linearly ordered measurable
key space with measurable singletons, suppose neither read repeats a `k`-mer, and equal windows
at positions `i` and `j` always have `i = s+j`. Suppose each read's selected key under the common
random permutation is uniform among its keys. Then *both* common-key marginals are the fraction
of unmodified aligned windows. No independence between the selections is assumed.
Sources: Liu and Li (2021), Hypothesis 1 and the count before Corollary 1,
doi:10.1371/journal.pcbi.1009229; the hypotheses on shared occurrences are explicit here. -/
theorem uniform_occurrence_marginals [DecidableEq α] [LinearOrder U] [MeasurableSpace U]
    [MeasurableSingletonClass U] [MeasurableSpace Ω] {μ : Measure Ω} (code : (Fin k → α) ↪ U)
    (π : Ω → Equiv.Perm U) (hk : k ≤ L) (x y : Fin L → α) (s : Fin L)
    (hx : Function.Injective (qGram x k)) (hy : Function.Injective (qGram y k))
    (hal : ∀ i j, qGram x k i = qGram y k j → i.val = s.val + j.val)
    (ux : HasLaw (fun ω => bucketKey code (π ω) hk x) (uniformOn (readKeys code x : Set U)) μ)
    (uy : HasLaw (fun ω => bucketKey code (π ω) hk y) (uniformOn (readKeys code y : Set U)) μ) :
    μ.real {ω | bucketKey code (π ω) hk x ∈ readKeys code y} = alignedFraction x y s k ∧
      μ.real {ω | bucketKey code (π ω) hk y ∈ readKeys code x} = alignedFraction x y s k := by
  have hc := shared_key_count code x y s hy hal
  have key_count (r : Fin L → α) (hr : Function.Injective (qGram r k)) :
      (readKeys code r).card = L + 1 - k := by
    unfold readKeys
    have hinj : Function.Injective (fun i => code (qGram r k i)) := code.injective.comp hr
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  rw [uniform_key_mem _ ux, uniform_key_mem _ uy, inter_comm (readKeys code y), hc,
    key_count x hx, key_count y hy]
  exact ⟨rfl, rfl⟩

/-- On a probability space, for two length-`L` reads with decidable equality, an offset `s < L`,
a fitting width `k`, injective codes in a linear order and a common random permutation, suppose
the measurable event that each read's selected key occurs in the other has probability equal to
the aligned fraction `(N-(s+t))/N`. If the two events are independent, the probability of the
same bucket is that fraction squared. `uniform_occurrence_marginals` gives sufficient conditions
for those marginals; a shared random order alone does not imply independence.
Sources: Liu and Li (2021), Hypothesis 1 and Corollary 1, doi:10.1371/journal.pcbi.1009229;
the within-round independence condition is made explicit here. -/
theorem shared_minimizer_probability [DecidableEq α] [LinearOrder U] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (code : (Fin k → α) ↪ U) (π : Ω → Equiv.Perm U)
    (hk : k ≤ L) (x y : Fin L → α) (s : Fin L)
    (hmx : MeasurableSet {ω | bucketKey code (π ω) hk x ∈ readKeys code y})
    (hmy : MeasurableSet {ω | bucketKey code (π ω) hk y ∈ readKeys code x}) (hind : IndepSet
      {ω | bucketKey code (π ω) hk x ∈ readKeys code y}
      {ω | bucketKey code (π ω) hk y ∈ readKeys code x} μ)
    (hx : μ.real {ω | bucketKey code (π ω) hk x ∈ readKeys code y} = alignedFraction x y s k)
    (hy : μ.real {ω | bucketKey code (π ω) hk y ∈ readKeys code x} = alignedFraction x y s k) :
    μ.real {ω | bucketKey code (π ω) hk x = bucketKey code (π ω) hk y} =
      alignedFraction x y s k ^ 2 := by
  have he : {ω | bucketKey code (π ω) hk x = bucketKey code (π ω) hk y} =
      {ω | bucketKey code (π ω) hk x ∈ readKeys code y} ∩
      {ω | bucketKey code (π ω) hk y ∈ readKeys code x} :=
    Set.ext fun ω => bucketKey_eq_iff code (π ω) hk x y
  rw [he, measureReal_def, (indepSet_iff_measure_inter_eq_mul hmx hmy μ).1 hind,
    ENNReal.toReal_mul]
  change μ.real _ * μ.real _ = _
  rw [hx, hy, pow_two]

/-- For two reads of length `L`, a fitting `k`, injective codes into a finite linearly ordered
key universe and a uniformly random permutation (with measurable singletons), the probability
of a shared minimizer is the number of distinct common keys divided by the number in the union.
Sources: Liu and Li (2021), Definitions of minimizers and maximizers,
doi:10.1371/journal.pcbi.1009229;
the random-order law uses Broder (1997), *On the resemblance and containment of documents*. -/
theorem uniform_shared_minimizer [LinearOrder U] [Finite U] [MeasurableSpace (Equiv.Perm U)]
    [MeasurableSingletonClass (Equiv.Perm U)] (code : (Fin k → α) ↪ U) (hk : k ≤ L)
    (x y : Fin L → α) : uniformOn Set.univ {π | bucketKey code π hk x = bucketKey code π hk y} =
      ((readKeys code x ∩ readKeys code y).card : ENNReal) /
        (readKeys code x ∪ readKeys code y).card := by
  have hset : {π | bucketKey code π hk x = bucketKey code π hk y} =
      {π | minHash π (readKeys code x) = minHash π (readKeys code y)} :=
    Set.ext fun π => minHashElem_eq_minHashElem_iff π _ _
  rw [hset]
  exact uniformOn_minHash_collision _ _ ((keys_nonempty code x hk).mono subset_union_left)

private theorem collision_ratios {C N : ℝ} (hC : 0 ≤ C) (hN : 0 < N) (hle : C ≤ N) :
    (C / N) ^ 2 ≤ C / (2 * N - C) ∧
      (C / (2 * N - C) = (C / N) ^ 2 ↔ C = 0 ∨ C = N) := by
  have hd : 0 < 2 * N - C := by linarith
  have hgap : C / (2 * N - C) - (C / N) ^ 2 = C * (N - C) ^ 2 / ((2 * N - C) * N ^ 2) := by
    field_simp
    ring
  constructor
  · apply sub_nonneg.mp
    rw [hgap]
    positivity
  · rw [← sub_eq_zero, hgap]
    simp [div_eq_zero_iff, hd.ne', hN.ne', sub_eq_zero, eq_comm (a := N) (b := C)]

/-- For two equal-length reads, a fitting width, injective word codes into a finite linearly
ordered universe with measurable singletons on its permutations, suppose each read has `N`
distinct keys and `C` are common. Under a uniformly random shared order, the hit probability
is `C/(2N-C) ≥ (C/N)²`; equality holds exactly when `C=0` or `C=N`.
Sources: Liu and Li (2021), Hypothesis 1 and Corollary 1, doi:10.1371/journal.pcbi.1009229;
the comparison under one random order is derived from the MinHash collision law. -/
theorem uniform_shared_minimizer_comparison [LinearOrder U] [Finite U]
    [MeasurableSpace (Equiv.Perm U)] [MeasurableSingletonClass (Equiv.Perm U)]
    (code : (Fin k → α) ↪ U) (hk : k ≤ L) (x y : Fin L → α)
    (he : (readKeys code x).card = (readKeys code y).card) :
    let N : ℝ := (readKeys code x).card
    let C : ℝ := (readKeys code x ∩ readKeys code y).card
    let p := (uniformOn Set.univ).real {π | bucketKey code π hk x = bucketKey code π hk y}
    p = C / (2 * N - C) ∧ (C / N) ^ 2 ≤ p ∧ (p = (C / N) ^ 2 ↔ C = 0 ∨ C = N) := by
  dsimp only
  rw [measureReal_def, uniform_shared_minimizer, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]
  let A := readKeys code x
  let B := readKeys code y
  have he' : (A.card : ℝ) = B.card := by exact_mod_cast he
  have hc : ((A ∪ B).card : ℝ) + (A ∩ B).card = A.card + B.card := by
    exact_mod_cast card_union_add_card_inter A B
  have hd : ((A ∪ B).card : ℝ) = 2 * A.card - (A ∩ B).card := by linarith
  rw [hd]
  refine ⟨rfl, collision_ratios (by positivity) ?_ ?_⟩
  · exact_mod_cast card_pos.mpr (keys_nonempty code x hk)
  · exact_mod_cast card_le_card (show A ∩ B ⊆ A from inter_subset_left)

/-- For two equal-length reads and `n` fitting widths `w i`, injective encodings into a linearly
ordered key type and a common random order per round, round `i` is a hit if the reads receive the
same extremal key. The union of these events is exactly co-bucketing in at least one round.
Sources: Liu and Li (2021), Efficient detection of weight-lightest edges,
doi:10.1371/journal.pcbi.1009229. -/
def roundHit [LinearOrder U] (w : Fin n → ℕ) (hw : ∀ i, w i ≤ L)
    (code : ∀ i, (Fin (w i) → α) ↪ U) (π : Fin n → Ω → Equiv.Perm U)
    (x y : Fin L → α) (i : Fin n) : Set Ω :=
  {ω | bucketKey (code i) (π i ω) (hw i) x = bucketKey (code i) (π i ω) (hw i) y}

private theorem prob_union {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Fin n → Set Ω}
    (hm : ∀ i, MeasurableSet (E i)) (hi : iIndepSet E μ) :
    μ.real (⋃ i, E i) = 1 - ∏ i, (1 - μ.real (E i)) := by
  have := hi.isProbabilityMeasure
  have h := ((iIndepSet_iff_iIndep _ _).1 hi).meas_iInter (s := fun i => (E i)ᶜ)
    (fun i => (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (E i))).compl)
  have hc : μ.real (⋃ i, E i)ᶜ = ∏ i, μ.real (E i)ᶜ := by
    simpa only [measureReal_def, Set.compl_iUnion, ENNReal.toReal_prod] using
      congrArg ENNReal.toReal h
  simp only [measureReal_compl (MeasurableSet.iUnion hm), probReal_univ,
    fun i => measureReal_compl (μ := μ) (hm i)] at hc
  linarith

private theorem worst_round {p : Fin n → ℝ} {q : ℝ} (hq : ∀ i, q ≤ p i) (hp : ∀ i, p i ≤ 1) :
    (∏ i, (1 - p i)) ≤ (1 - q) ^ n ∧
      ((∏ i, (1 - p i)) = (1 - q) ^ n ↔ ∀ i, p i = q) := by
  have hle := prod_le_prod₀ (s := (univ : Finset (Fin n))) (fun i _ => sub_nonneg.mpr (hp i))
    (fun i _ => sub_le_sub_left (hq i) 1)
  refine ⟨by simpa using hle, ?_, fun h => by simp [h]⟩
  intro he i
  by_contra hne
  have hlt : q < p i := lt_of_le_of_ne (hq i) (Ne.symm hne)
  have hpos : 0 < 1 - q := sub_pos.mpr (hlt.trans_le (hp i))
  have hstrict : (∏ j, (1 - p j)) < ∏ _j : Fin n, (1 - q) := by
    rw [← mul_prod_erase univ (fun j => 1 - p j) (mem_univ i),
      ← mul_prod_erase univ (fun _ : Fin n => 1 - q) (mem_univ i)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (prod_le_prod₀
      (fun j _ => sub_nonneg.mpr (hp j)) (fun j _ => sub_le_sub_left (hq j) 1))
      (sub_nonneg.mpr (hp i))) (mul_lt_mul_of_pos_right (sub_lt_sub_left hlt 1)
      (prod_pos fun _ _ => hpos))
  simp [he] at hstrict

/-- For two length-`L` reads, `n` fitting widths, injective encodings in a linear order and a
random permutation per round, suppose the co-bucketing events `E i` are measurable and mutually
independent under `μ`. If `q` bounds all their probabilities `p i` from below, the probability
of sharing at least one block is `1 - ∏ (1 - p i) ≥ 1 - (1 - q)^n`. Equality in the lower bound
holds exactly when every `p i = q`. This includes zero rounds and probabilities zero and one.
Sources: Liu and Li (2021), Proposition 1,
doi:10.1371/journal.pcbi.1009229;
the non-strict bound and equality characterization are derived here. -/
theorem multi_minimizer_detection [LinearOrder U] [MeasurableSpace Ω] {μ : Measure Ω}
    (w : Fin n → ℕ) (hw : ∀ i, w i ≤ L) (code : ∀ i, (Fin (w i) → α) ↪ U)
    (π : Fin n → Ω → Equiv.Perm U) (x y : Fin L → α) (q : ℝ)
    (hm : ∀ i, MeasurableSet (roundHit w hw code π x y i))
    (hi : iIndepSet (roundHit w hw code π x y) μ)
    (hq : ∀ i, q ≤ μ.real (roundHit w hw code π x y i)) :
    let E := roundHit w hw code π x y
    μ.real (⋃ i, E i) = 1 - ∏ i, (1 - μ.real (E i)) ∧
      1 - (1 - q) ^ n ≤ μ.real (⋃ i, E i) ∧
      (μ.real (⋃ i, E i) = 1 - (1 - q) ^ n ↔ ∀ i, μ.real (E i) = q) := by
  dsimp only
  have := hi.isProbabilityMeasure
  obtain ⟨hle, heq⟩ := worst_round hq (fun _ => measureReal_le_one)
  rw [prob_union hm hi]
  exact ⟨rfl, sub_le_sub_left hle 1, by simpa only [sub_right_inj] using heq⟩

/-- For two equal-length reads with decidable symbol equality and a fixed offset `s < L`,
let `j` index a largest fitting width among `n` indexing rounds, each with injective codes in a
linear order and a random permutation. Suppose the measurable hit events are mutually independent
and their probabilities are the squared aligned fractions for their widths. Then the probability
of co-bucketing is at least `1 - (1 - p j)^n`, with `p j` the actual hit probability at `j`.
Sources: Liu and Li (2021), Proposition 1, doi:10.1371/journal.pcbi.1009229;
the non-strict bound uses monotonicity of the normalized aligned count. -/
theorem largest_width_bound [DecidableEq α] [LinearOrder U] [MeasurableSpace Ω] {μ : Measure Ω}
    (w : Fin n → ℕ) (hw : ∀ i, w i ≤ L) (code : ∀ i, (Fin (w i) → α) ↪ U)
    (π : Fin n → Ω → Equiv.Perm U) (x y : Fin L → α) (s : Fin L) (j : Fin n)
    (hj : ∀ i, w i ≤ w j) (hm : ∀ i, MeasurableSet (roundHit w hw code π x y i))
    (hi : iIndepSet (roundHit w hw code π x y) μ) (hp : ∀ i,
      μ.real (roundHit w hw code π x y i) = alignedFraction x y s (w i) ^ 2) :
    1 - (1 - μ.real (roundHit w hw code π x y j)) ^ n ≤
      μ.real (⋃ i, roundHit w hw code π x y i) := by
  apply (multi_minimizer_detection w hw code π x y _ hm hi ?_).2.1
  intro i
  rw [hp j, hp i]
  apply pow_le_pow_left₀ _ (alignedFraction_antitone x y s (hj i))
  unfold alignedFraction
  positivity

end Domains.Biology.Bioinformatics.HammingShiftingMinimizers
