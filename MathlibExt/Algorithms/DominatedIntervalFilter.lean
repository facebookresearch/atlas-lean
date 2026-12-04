/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Plane-sweep filtering of dominated weighted intervals

A family `S : ι → Segment α` assigns to every index an integer segment `[start, stop]` with
`start ≤ stop` and a score in a linear order `α`. Segment `i` is redundant (`IsRedundant S i`)
when at every position it covers, some segment covers that position with a strictly higher
score. Scores need not be distinct. The good segments (`goodSet S`) are those that are not
redundant. This is the alignment filter of Jain, Koren, Dilthey, Phillippy and Aluru (2018),
Section 2.2, with the mappings of a query laid out on the query coordinate and weighted by
alignment score.

Segment `s` has a start event at `s.start` and an end event at `s.stop + 1`. The module proves
that the set of segments covering a position is constant between consecutive event coordinates,
and that a segment is good exactly when it covers some event coordinate at which no covering
segment has a larger score (`not_isRedundant_iff_exists_isTopAt`,
`not_isRedundant_iff_exists_eventRange`).

The sweep (`sweep S`, for a finite linearly ordered index type `ι`) visits the event
coordinates in increasing order. At each coordinate it first deletes every segment ending there
and inserts every segment starting there. Then, except at the last coordinate, it walks the
segments in the tree from the largest key through decreasing keys, where `key` orders by score,
then by start, then by index. It marks each visited segment of maximum score as good and stops
at the first visited segment that has a smaller score or is already marked. The module proves
that the sweep marks exactly the good segments (`sweep_marked_eq_goodSet`), that it makes `n`
insertions and `n` deletions for `n` segments, and that its walks visit at most one segment
per newly marked segment plus one per event coordinate (`markWalk_snd_le`,
`sweep_visits_le`). Charging every insertion, deletion and visit `Nat.log 2 n + 1` units, the
sweep costs at most `5 n (⌊log₂ n⌋ + 1)` (`sweepCost_le`). Sorting the event coordinates is not
charged.

`IsCoveredByHigher K S i` is the coverage criterion with `K` higher-scoring segments; for
`K = 1` it is redundancy (`isCoveredByHigher_one_iff`).

## References

* C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for
  computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Sections
  2.2.1 and 2.2.3 (Lemma 1, Lemma 2, Theorem 1) and Section 2.3,
  <https://doi.org/10.1093/bioinformatics/bty597>.
-/

@[expose] public section

namespace MathlibExt.Algorithms.DominatedIntervalFilter

/-- **Weighted integer segment.** A segment has integer endpoints `start` and `stop` with
`start ≤ stop` on the query coordinate and a score `score : α`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
structure Segment (α : Type*) where
  start : ℤ
  stop : ℤ
  score : α
  start_le_stop : start ≤ stop

namespace Segment

variable {α : Type*}

/-- **Positions covered by a segment.** The segment `s` covers the integer `x` when
`s.start ≤ x` and `x ≤ s.stop`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
def Covers (s : Segment α) (x : ℤ) : Prop := s.start ≤ x ∧ x ≤ s.stop

instance (s : Segment α) (x : ℤ) : Decidable (s.Covers x) :=
  inferInstanceAs (Decidable (_ ∧ _))

end Segment

variable {ι α : Type*} [LinearOrder α]

/-- **Redundant segment.** Segment `i` of the family `S` is redundant when for every position
`x` it covers there is a segment `j` of `S` covering `x` with `(S i).score < (S j).score`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
def IsRedundant (S : ι → Segment α) (i : ι) : Prop :=
  ∀ x, (S i).Covers x → ∃ j, (S j).Covers x ∧ (S i).score < (S j).score

instance [Fintype ι] (S : ι → Segment α) (i : ι) : Decidable (IsRedundant S i) :=
  decidable_of_iff (∀ x ∈ Finset.Icc (S i).start (S i).stop,
      ∃ j, (S j).Covers x ∧ (S i).score < (S j).score)
    (by simp only [Finset.mem_Icc, IsRedundant, Segment.Covers])

/-- **Top segment at a position.** Segment `i` is a top segment of `S` at `x` when it covers `x`
and `(S j).score ≤ (S i).score` for every segment `j` of `S` covering `x`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, proof of Lemma 1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
def IsTopAt (S : ι → Segment α) (x : ℤ) (i : ι) : Prop :=
  (S i).Covers x ∧ ∀ j, (S j).Covers x → (S j).score ≤ (S i).score

instance [Fintype ι] (S : ι → Segment α) (x : ℤ) (i : ι) : Decidable (IsTopAt S x i) :=
  inferInstanceAs (Decidable (_ ∧ _))

section Fintype

variable [Fintype ι]

/-- **Good segments.** The finite set of indices `i` such that segment `i` of `S` is not
redundant.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
def goodSet (S : ι → Segment α) : Finset ι :=
  Finset.univ.filter fun i => ¬ IsRedundant S i

/-- **Event coordinates.** The set of start events `(S i).start` and end events
`(S i).stop + 1` of the segments of `S`, which reads each segment as the half-open interval
from `start` to `stop + 1`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, <https://doi.org/10.1093/bioinformatics/bty597>. -/
def eventCoords (S : ι → Segment α) : Finset ℤ :=
  Finset.univ.image (fun i => (S i).start) ∪ Finset.univ.image (fun i => (S i).stop + 1)

/-- **Sorted event coordinates.** The increasing enumeration `(eventCoords S).orderEmbOfFin rfl`
of the event coordinates of `S`, indexed from `0`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, <https://doi.org/10.1093/bioinformatics/bty597>. -/
def eventPoint (S : ι → Segment α) : Fin (eventCoords S).card ↪o ℤ :=
  (eventCoords S).orderEmbOfFin rfl

/-- **Active segments at a position.** The finite set of indices `i` such that segment `i` of
`S` covers `x`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, <https://doi.org/10.1093/bioinformatics/bty597>. -/
def active (S : ι → Segment α) (x : ℤ) : Finset ι :=
  Finset.univ.filter fun i => (S i).Covers x

/-- **Covered by `K` higher-scoring segments.** Segment `i` of `S` is covered by `K`
higher-scoring segments when for every position `x` it covers, at least `K` segments `j` of `S`
cover `x` with `(S i).score < (S j).score`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.3, <https://doi.org/10.1093/bioinformatics/bty597>; P. Berman, Z. Zhang, Y. I. Wolf,
E. V. Koonin and W. Miller, "Winnowing sequences from a database search", Proceedings of the
Third Annual International Conference on Computational Molecular Biology (1999), 50–58. -/
def IsCoveredByHigher (K : ℕ) (S : ι → Segment α) (i : ι) : Prop :=
  ∀ x, (S i).Covers x →
    K ≤ (Finset.univ.filter fun j => (S j).Covers x ∧ (S i).score < (S j).score).card

instance (K : ℕ) (S : ι → Segment α) (i : ι) : Decidable (IsCoveredByHigher K S i) :=
  decidable_of_iff (∀ x ∈ Finset.Icc (S i).start (S i).stop,
      K ≤ (Finset.univ.filter fun j => (S j).Covers x ∧ (S i).score < (S j).score).card)
    (by simp only [Finset.mem_Icc, IsCoveredByHigher, Segment.Covers])

end Fintype

/-- **Score-then-start order.** `Precedes S i j` holds when `(S i).score < (S j).score`, or
`(S i).score = (S j).score` and `(S i).start < (S j).start`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, <https://doi.org/10.1093/bioinformatics/bty597>. -/
def Precedes (S : ι → Segment α) (i j : ι) : Prop :=
  (S i).score < (S j).score ∨ ((S i).score = (S j).score ∧ (S i).start < (S j).start)

section Sweep

variable [LinearOrder ι]

/-- **Sweep-line key.** The key of segment `i` is `toLex ((S i).score, toLex ((S i).start, i))`,
compared lexicographically by score, then by start, then by index.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, <https://doi.org/10.1093/bioinformatics/bty597>. -/
def key (S : ι → Segment α) (i : ι) : α ×ₗ (ℤ ×ₗ ι) :=
  toLex ((S i).score, toLex ((S i).start, i))

/-- **Key-maximal segment.** For a nonempty finite set `C` of indices, the index whose key is
the largest key of the elements of `C`, read off the last component of that key.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3 (`mark_good` as maximum and predecessor operations),
<https://doi.org/10.1093/bioinformatics/bty597>. -/
def maxByKey (S : ι → Segment α) (C : Finset ι) (h : C.Nonempty) : ι :=
  (ofLex (ofLex ((C.image (key S)).max' (h.image _))).2).2

/-- **Decreasing-key enumeration.** `byKeyDesc S n C` lists `C` by repeatedly taking the
key-maximal remaining element and erasing it, at most `n` times, starting with `C`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3 (traversal in decreasing order from the maximum),
<https://doi.org/10.1093/bioinformatics/bty597>. -/
def byKeyDesc (S : ι → Segment α) : ℕ → Finset ι → List ι
  | 0, _ => []
  | n + 1, C =>
    if h : C.Nonempty then maxByKey S C h :: byKeyDesc S n (C.erase (maxByKey S C h)) else []

/-- **Increasing enumeration of integers.** `sortAsc n R` lists `R` by repeatedly taking the
smallest remaining element and erasing it, at most `n` times, starting with `R`. It is a
bounded-length form of `Finset.sort` that `decide` can evaluate; for `R.card ≤ n` it equals
`R.sort (· ≤ ·)` (`sortAsc_eq_sort`).

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3 (the sweep line moving from left to right),
<https://doi.org/10.1093/bioinformatics/bty597>. -/
def sortAsc : ℕ → Finset ℤ → List ℤ
  | 0, _ => []
  | n + 1, R => if h : R.Nonempty then R.min' h :: sortAsc n (R.erase (R.min' h)) else []

/-- **Early-stopping marking walk.** `markWalk S top l M` visits the list `l` in order. At a
segment `i` with `(S i).score = top` and `i ∉ M` it inserts `i` into `M` and goes on; at any
other segment it stops. It returns the final marked set and the number of segments visited,
counting the segment at which it stops; on the empty list it visits nothing.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3 (revised `mark_good`), <https://doi.org/10.1093/bioinformatics/bty597>. -/
def markWalk (S : ι → Segment α) (top : α) : List ι → Finset ι → Finset ι × ℕ
  | [], M => (M, 0)
  | i :: l, M =>
    if (S i).score = top ∧ i ∉ M then Prod.map id Nat.succ (markWalk S top l (insert i M))
    else (M, 1)

/-- **Sweep state.** The set `tree` of segments held by the sweep-line tree, the set `marked`
of segments marked good, and the numbers `inserts`, `deletes` and `visits` of insertions,
deletions and walk visits made so far.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, <https://doi.org/10.1093/bioinformatics/bty597>. -/
structure SweepState (ι : Type*) where
  tree : Finset ι
  marked : Finset ι
  inserts : ℕ
  deletes : ℕ
  visits : ℕ

variable [Fintype ι]

/-- **One sweep step.** At the coordinate `x`, delete from `st.tree` the segments `i` with
`(S i).stop + 1 = x`, insert the segments `i` with `(S i).start = x`, and add the numbers of
deleted and inserted segments to `st.deletes` and `st.inserts`. If moreover `walk` is true and
the list `byKeyDesc S L.card L` of the new tree `L` is nonempty, run `markWalk` on that list from
`st.marked`, with `top` the score of its first segment, and add its visits to `st.visits`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, Algorithm 1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
def sweepStep (S : ι → Segment α) (x : ℤ) (walk : Bool) (st : SweepState ι) : SweepState ι :=
  let ending := st.tree.filter fun i => (S i).stop + 1 = x
  let starting := Finset.univ.filter fun i => (S i).start = x
  let L := st.tree \ ending ∪ starting
  let r : Finset ι × ℕ :=
    if walk then
      match byKeyDesc S L.card L with
      | [] => (st.marked, 0)
      | m :: l => markWalk S (S m).score (m :: l) st.marked
    else (st.marked, 0)
  ⟨L, r.1, st.inserts + starting.card, st.deletes + ending.card, st.visits + r.2⟩

/-- **Sweep over a list of coordinates.** `sweepRun S l st` applies `sweepStep` at the
coordinates of `l` in order, with `walk` true at every coordinate except the last one.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, Algorithm 1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
def sweepRun (S : ι → Segment α) : List ℤ → SweepState ι → SweepState ι
  | [], st => st
  | x :: xs, st => sweepRun S xs (sweepStep S x (!xs.isEmpty) st)

/-- **Plane-sweep filter.** `sweepRun` over `sortAsc (eventCoords S).card (eventCoords S)`,
started from the empty tree with nothing marked and all three counters `0`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, Algorithm 1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
def sweep (S : ι → Segment α) : SweepState ι :=
  sweepRun S (sortAsc (eventCoords S).card (eventCoords S)) ⟨∅, ∅, 0, 0, 0⟩

/-- **Sweep cost.** With `n = Fintype.card ι`, the number of insertions, deletions and walk
visits of `sweep S`, each charged `Nat.log 2 n + 1` units.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, Theorem 1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
def sweepCost (S : ι → Segment α) : ℕ :=
  ((sweep S).inserts + (sweep S).deletes + (sweep S).visits) * (Nat.log 2 (Fintype.card ι) + 1)

end Sweep

section Coverage

variable [Fintype ι] {S : ι → Segment α}

omit [LinearOrder α] in
private theorem start_mem_eventCoords (i : ι) : (S i).start ∈ eventCoords S := by
  simp [eventCoords]

omit [LinearOrder α] in
private theorem stop_add_one_mem_eventCoords (i : ι) : (S i).stop + 1 ∈ eventCoords S := by
  simp [eventCoords]

omit [LinearOrder α] in
private theorem mem_active {x : ℤ} {i : ι} : i ∈ active S x ↔ (S i).Covers x := by
  simp [active]

omit [LinearOrder α] in
/-- **Coverage is constant between event coordinates.** For integers `x ≤ y` such that no event
coordinate `z` of `S` satisfies `x < z ≤ y`, every segment of `S` covers `y` exactly when it
covers `x`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, proof of Lemma 1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem covers_iff_of_forall_not_mem {x y : ℤ} (hxy : x ≤ y)
    (h : ∀ z ∈ eventCoords S, ¬ (x < z ∧ z ≤ y)) (j : ι) :
    (S j).Covers y ↔ (S j).Covers x := by
  have h1 := h _ (start_mem_eventCoords (S := S) j)
  have h2 := h _ (stop_add_one_mem_eventCoords (S := S) j)
  simp only [Segment.Covers]
  omega

omit [LinearOrder α] in
/-- **Active sets are constant on event ranges.** For every index `j` of the increasing
enumeration of the event coordinates of `S` with `j + 1` also an index, every segment of `S`
covering a position `y` with `eventPoint S j ≤ y < eventPoint S (j + 1)` covers
`eventPoint S j`, and conversely: `active S y = active S (eventPoint S j)`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, proof of Lemma 1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem active_eq_of_mem_Ico (j : Fin (eventCoords S).card)
    (hj : j.1 + 1 < (eventCoords S).card) {y : ℤ}
    (hy : y ∈ Set.Ico (eventPoint S j) (eventPoint S ⟨j.1 + 1, hj⟩)) :
    active S y = active S (eventPoint S j) := by
  have hno : ∀ z ∈ eventCoords S, ¬ (eventPoint S j < z ∧ z ≤ y) := by
    intro z hz ⟨hz1, hz2⟩
    have hr : z ∈ Set.range (eventPoint S) := by
      simpa [eventPoint, Finset.range_orderEmbOfFin] using hz
    obtain ⟨m, rfl⟩ := hr
    have hjm : j < m := (eventPoint S).lt_iff_lt.mp hz1
    have hle : (⟨j.1 + 1, hj⟩ : Fin _) ≤ m := Fin.mk_le_of_le_val (Fin.lt_def.mp hjm)
    exact absurd ((eventPoint S).le_iff_le.mpr hle) (not_le.mpr (lt_of_le_of_lt hz2 hy.2))
  ext i
  rw [mem_active, mem_active]
  exact covers_iff_of_forall_not_mem hy.1 hno i

/-- **Good segments are top segments at event coordinates.** Segment `i` of `S` is not redundant
exactly when there is an event coordinate `x` of `S` at which `i` is a top segment: `i` covers
`x` and no segment covering `x` has a larger score.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, Lemma 1 and its proof, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem not_isRedundant_iff_exists_isTopAt (i : ι) :
    ¬ IsRedundant S i ↔ ∃ x ∈ eventCoords S, IsTopAt S x i := by
  constructor
  · intro h
    simp only [IsRedundant, not_forall, not_exists, not_and, not_lt] at h
    obtain ⟨x, hx, hmax⟩ := h
    have hT : ((eventCoords S).filter (· ≤ x)).Nonempty :=
      ⟨(S i).start, Finset.mem_filter.mpr ⟨start_mem_eventCoords i, hx.1⟩⟩
    have hmem := Finset.mem_filter.mp (((eventCoords S).filter (· ≤ x)).max'_mem hT)
    have hno : ∀ z ∈ eventCoords S,
        ¬ (((eventCoords S).filter (· ≤ x)).max' hT < z ∧ z ≤ x) := by
      intro z hz ⟨hz1, hz2⟩
      exact absurd (((eventCoords S).filter (· ≤ x)).le_max' z
        (Finset.mem_filter.mpr ⟨hz, hz2⟩)) (not_le.mpr hz1)
    have hc := covers_iff_of_forall_not_mem hmem.2 hno
    exact ⟨_, hmem.1, (hc i).mp hx, fun j hj => hmax j ((hc j).mpr hj)⟩
  · rintro ⟨x, -, hx, hmax⟩ hred
    obtain ⟨j, hj, hlt⟩ := hred x hx
    exact absurd (hmax j hj) (not_le.mpr hlt)

/-- **Good segments are maximal on some event range.** With
`x₀ < x₁ < ⋯ < x_{k-1}` the event coordinates of `S` (`x_j = eventPoint S j`, indexed from `0`),
segment `i` is not redundant exactly when for some `j` with `j + 1 < k` the range
`[x_j, x_{j+1})` meets `[(S i).start, (S i).stop + 1)` and `i` is a top segment at `x_j`, that
is, `i` is active at `x_j` and has the maximum score among the segments active there.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, Lemma 1 and its proof, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem not_isRedundant_iff_exists_eventRange (i : ι) :
    ¬ IsRedundant S i ↔ ∃ (j : Fin (eventCoords S).card) (hj : j.1 + 1 < (eventCoords S).card),
      (Set.Ico (eventPoint S j) (eventPoint S ⟨j.1 + 1, hj⟩) ∩
        Set.Ico (S i).start ((S i).stop + 1)).Nonempty ∧ IsTopAt S (eventPoint S j) i := by
  rw [not_isRedundant_iff_exists_isTopAt]
  constructor
  · rintro ⟨x, hxE, hx⟩
    have hr : ∀ z ∈ eventCoords S, z ∈ Set.range (eventPoint S) := fun z hz => by
      simpa [eventPoint, Finset.range_orderEmbOfFin] using hz
    obtain ⟨j, rfl⟩ := hr x hxE
    obtain ⟨m, hm⟩ := hr _ (stop_add_one_mem_eventCoords (S := S) i)
    have hjm : j < m := (eventPoint S).lt_iff_lt.mp (by rw [hm]; have := hx.1.2; omega)
    have hj : j.1 + 1 < (eventCoords S).card := by
      have := Fin.lt_def.mp hjm; have := m.2; omega
    refine ⟨j, hj, ⟨eventPoint S j, ⟨le_rfl, ?_⟩, ⟨hx.1.1, by have := hx.1.2; omega⟩⟩, hx⟩
    exact (eventPoint S).lt_iff_lt.mpr (Fin.lt_def.mpr (Nat.lt_succ_self _))
  · rintro ⟨j, -, -, hx⟩
    exact ⟨eventPoint S j, Finset.orderEmbOfFin_mem _ rfl j, hx⟩

/-- **Coverage by one higher segment is redundancy.** Segment `i` of `S` is covered by `1`
higher-scoring segment at each of its positions exactly when it is redundant.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.3, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem isCoveredByHigher_one_iff (i : ι) : IsCoveredByHigher 1 S i ↔ IsRedundant S i := by
  simp only [IsCoveredByHigher, IsRedundant, Finset.one_le_card, Finset.filter_nonempty_iff,
    Finset.mem_univ, true_and]

omit [LinearOrder α] in
/-- **At most two event coordinates per segment.** The number of event coordinates of `S` is at
most twice the number of segments.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.2, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem card_eventCoords_le : (eventCoords S).card ≤ 2 * Fintype.card ι := by
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_image_le (s := (Finset.univ : Finset ι)) (f := fun i => (S i).start)
  have h2 := Finset.card_image_le (s := (Finset.univ : Finset ι)) (f := fun i => (S i).stop + 1)
  rw [Finset.card_univ] at h1 h2
  omega

end Coverage

section SweepProofs

variable [LinearOrder ι] {S : ι → Segment α}

/-- **The key order refines score-then-start.** For indices `i` and `j` with `Precedes S i j`,
`key S i < key S j`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem key_lt_key_of_precedes {i j : ι} (h : Precedes S i j) : key S i < key S j := by
  simp only [key]
  rcases h with h | ⟨h1, h2⟩
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨h1, Prod.Lex.toLex_lt_toLex.mpr (Or.inl h2)⟩)

omit [LinearOrder α] [LinearOrder ι] in
private theorem key_injective : Function.Injective (key S) := by
  intro i j h
  have := congrArg (fun k : α ×ₗ (ℤ ×ₗ ι) => (ofLex (ofLex k).2).2) h
  simpa [key] using this

private theorem score_le_of_key_lt {i j : ι} (h : key S i < key S j) :
    (S i).score ≤ (S j).score := by
  rcases Prod.Lex.lt_iff.mp h with h | ⟨h, -⟩
  · exact le_of_lt h
  · exact le_of_eq h

private theorem score_le_of_key_le {i j : ι} (h : key S i ≤ key S j) :
    (S i).score ≤ (S j).score := by
  rcases lt_or_eq_of_le h with h | h
  · exact score_le_of_key_lt h
  · rw [key_injective h]

private theorem start_le_of_key_lt {i j : ι} (h : key S i < key S j)
    (hs : (S i).score = (S j).score) : (S i).start ≤ (S j).start := by
  rcases Prod.Lex.lt_iff.mp h with h | ⟨-, h⟩
  · exact absurd hs (ne_of_lt h)
  · rcases Prod.Lex.lt_iff.mp h with h | ⟨h, -⟩
    · exact le_of_lt h
    · exact le_of_eq h

private theorem maxByKey_spec (C : Finset ι) (h : C.Nonempty) :
    maxByKey S C h ∈ C ∧ ∀ j ∈ C, key S j ≤ key S (maxByKey S C h) := by
  obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp ((C.image (key S)).max'_mem (h.image _))
  have he : maxByKey S C h = j := by
    simp only [maxByKey]
    rw [← hjk]
    rfl
  rw [he]
  refine ⟨hj, fun t ht => ?_⟩
  rw [hjk]
  exact (C.image (key S)).le_max' _ (Finset.mem_image_of_mem _ ht)

private theorem mem_of_mem_byKeyDesc {n : ℕ} {C : Finset ι} {t : ι}
    (ht : t ∈ byKeyDesc S n C) : t ∈ C := by
  induction n generalizing C with
  | zero => simp [byKeyDesc] at ht
  | succ n ih =>
    simp only [byKeyDesc] at ht
    split_ifs at ht with h
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact (maxByKey_spec C h).1
      · exact Finset.mem_of_mem_erase (ih ht)
    · simp at ht

private theorem mem_byKeyDesc {n : ℕ} {C : Finset ι} (hn : C.card ≤ n) {t : ι} :
    t ∈ byKeyDesc S n C ↔ t ∈ C := by
  refine ⟨mem_of_mem_byKeyDesc, fun ht => ?_⟩
  induction n generalizing C with
  | zero => simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hn)] at ht
  | succ n ih =>
    have h : C.Nonempty := ⟨t, ht⟩
    simp only [byKeyDesc, h, ↓reduceDIte, List.mem_cons]
    by_cases hte : t = maxByKey S C h
    · exact Or.inl hte
    · refine Or.inr (ih ?_ (Finset.mem_erase.mpr ⟨hte, ht⟩))
      rw [Finset.card_erase_of_mem (maxByKey_spec C h).1]
      omega

private theorem pairwise_byKeyDesc (n : ℕ) (C : Finset ι) :
    (byKeyDesc S n C).Pairwise (fun a b => key S b < key S a) := by
  induction n generalizing C with
  | zero => simp [byKeyDesc]
  | succ n ih =>
    simp only [byKeyDesc]
    split_ifs with h
    · refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ih _⟩
      have hb' := Finset.mem_erase.mp (mem_of_mem_byKeyDesc hb)
      exact lt_of_le_of_ne ((maxByKey_spec C h).2 b hb'.2)
        (fun he => hb'.1 (key_injective he))
    · simp

private theorem mem_of_mem_sortAsc {n : ℕ} {R : Finset ℤ} {x : ℤ} (hx : x ∈ sortAsc n R) :
    x ∈ R := by
  induction n generalizing R with
  | zero => simp [sortAsc] at hx
  | succ n ih =>
    simp only [sortAsc] at hx
    split_ifs at hx with h
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact R.min'_mem h
      · exact Finset.mem_of_mem_erase (ih hx)
    · simp at hx

private theorem mem_sortAsc {n : ℕ} {R : Finset ℤ} (hn : R.card ≤ n) {x : ℤ} :
    x ∈ sortAsc n R ↔ x ∈ R := by
  refine ⟨mem_of_mem_sortAsc, fun hx => ?_⟩
  induction n generalizing R with
  | zero => simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hn)] at hx
  | succ n ih =>
    have h : R.Nonempty := ⟨x, hx⟩
    simp only [sortAsc, h, ↓reduceDIte, List.mem_cons]
    by_cases hxe : x = R.min' h
    · exact Or.inl hxe
    · refine Or.inr (ih ?_ (Finset.mem_erase.mpr ⟨hxe, hx⟩))
      rw [Finset.card_erase_of_mem (R.min'_mem h)]
      omega

private theorem pairwise_sortAsc (n : ℕ) (R : Finset ℤ) : (sortAsc n R).Pairwise (· < ·) := by
  induction n generalizing R with
  | zero => simp [sortAsc]
  | succ n ih =>
    simp only [sortAsc]
    split_ifs with h
    · refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ih _⟩
      have hb' := Finset.mem_erase.mp (mem_of_mem_sortAsc hb)
      exact lt_of_le_of_ne (R.min'_le b hb'.2) (Ne.symm hb'.1)
    · simp

/-- **Bounded increasing enumeration agrees with `Finset.sort`.** For every finite set `R` of
integers and every natural `n` with `R.card ≤ n`, `sortAsc n R = R.sort (· ≤ ·)`.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3 (the sweep line moving from left to right),
<https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem sortAsc_eq_sort {n : ℕ} {R : Finset ℤ} (hn : R.card ≤ n) :
    sortAsc n R = R.sort (· ≤ ·) :=
  (pairwise_sortAsc n R).sortedLT.eq_of_mem_iff (Finset.sortedLT_sort R)
    fun _ => (mem_sortAsc hn).trans (Finset.mem_sort _).symm

private theorem length_sortAsc_le (n : ℕ) (R : Finset ℤ) : (sortAsc n R).length ≤ R.card := by
  induction n generalizing R with
  | zero => simp [sortAsc]
  | succ n ih =>
    simp only [sortAsc]
    split_ifs with h
    · have := ih (R.erase (R.min' h))
      rw [Finset.card_erase_of_mem (R.min'_mem h)] at this
      have := h.card_pos
      simp only [List.length_cons]
      omega
    · simp

private theorem subset_markWalk_fst (top : α) (l : List ι) (M : Finset ι) :
    M ⊆ (markWalk S top l M).1 := by
  induction l generalizing M with
  | nil => simp [markWalk]
  | cons i l ih =>
    simp only [markWalk]
    split_ifs
    · exact (Finset.subset_insert i M).trans (ih _)
    · exact subset_rfl

/-- **Walk visits: one per newly marked segment plus one.** For every score `top`, list `l` and
marked set `M`, the number of segments visited by `markWalk S top l M` is at most the number of
segments it newly marks plus one.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, runtime argument before Theorem 1,
<https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem markWalk_snd_le (top : α) (l : List ι) (M : Finset ι) :
    (markWalk S top l M).2 ≤ ((markWalk S top l M).1 \ M).card + 1 := by
  induction l generalizing M with
  | nil => simp [markWalk]
  | cons i l ih =>
    simp only [markWalk]
    split_ifs with hi
    · simp only [Prod.map_fst, Prod.map_snd, id_eq, Nat.succ_eq_add_one]
      have h1 := ih (insert i M)
      have hs := subset_markWalk_fst (S := S) top l (insert i M)
      have e1 := Finset.card_sdiff_add_card_eq_card hs
      have e2 := Finset.card_sdiff_add_card_eq_card ((Finset.subset_insert i M).trans hs)
      rw [Finset.card_insert_of_notMem hi.2] at e1
      omega
    · simp

private theorem markWalk_fst (top : α) (l : List ι) (M : Finset ι)
    (hl : l.Pairwise (fun a b => key S b < key S a)) (htop : ∀ t ∈ l, (S t).score ≤ top)
    (hM : ∀ s ∈ M, s ∈ l → ∀ t ∈ l, (S t).score = (S s).score → key S t < key S s → t ∈ M) :
    (markWalk S top l M).1 = M ∪ (l.filter fun t => (S t).score = top).toFinset := by
  induction l generalizing M with
  | nil => simp [markWalk]
  | cons i l ih =>
    rw [List.pairwise_cons] at hl
    simp only [markWalk]
    split_ifs with hi
    · simp only [Prod.map_fst, id_eq]
      have hil : i ∉ l := fun h => lt_irrefl _ (hl.1 i h)
      rw [ih (insert i M) hl.2 (fun t ht => htop t (List.mem_cons_of_mem _ ht))]
      · ext t
        simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_filter,
          List.mem_cons, decide_eq_true_eq]
        constructor
        · rintro ((rfl | h) | ⟨h1, h2⟩)
          · exact Or.inr ⟨Or.inl rfl, hi.1⟩
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr h1, h2⟩
        · rintro (h | ⟨rfl | h1, h2⟩)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨h1, h2⟩
      · intro s hs hsl t ht hts hkey
        rcases Finset.mem_insert.mp hs with rfl | hs
        · exact absurd hsl hil
        · exact Finset.mem_insert_of_mem
            (hM s hs (List.mem_cons_of_mem _ hsl) t (List.mem_cons_of_mem _ ht) hts hkey)
    · ext t
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_filter, List.mem_cons,
        decide_eq_true_eq]
      refine ⟨fun h => Or.inl h, ?_⟩
      rintro (h | ⟨rfl | ht, hts⟩)
      · exact h
      · by_contra hn
        exact hi ⟨hts, hn⟩
      · by_cases his : (S i).score = top
        · have hiM : i ∈ M := by
            by_contra hn
            exact hi ⟨his, hn⟩
          exact hM i hiM (List.mem_cons_self) t (List.mem_cons_of_mem _ ht)
            (hts.trans his.symm) (hl.1 t ht)
        · exact absurd (le_antisymm (htop i List.mem_cons_self)
            (hts ▸ score_le_of_key_lt (hl.1 t ht))) his

variable [Fintype ι]

/-- The invariant of the sweep after processing the coordinates `p`, an initial segment of the
increasing list of event coordinates. -/
private def Inv (S : ι → Segment α) (p : List ℤ) (st : SweepState ι) : Prop :=
  st.tree = (Finset.univ.filter fun i => (S i).start ∈ p ∧ (S i).stop + 1 ∉ p) ∧
  st.marked = (Finset.univ.filter fun i => ∃ y ∈ p, IsTopAt S y i) ∧
  st.inserts = (Finset.univ.filter fun i => (S i).start ∈ p).card ∧
  st.deletes = (Finset.univ.filter fun i => (S i).stop + 1 ∈ p).card ∧
  st.visits ≤ st.marked.card + p.length

omit [LinearOrder ι] in
private theorem inv_nil : Inv S [] ⟨∅, ∅, 0, 0, 0⟩ := by
  simp [Inv]

private theorem card_filter_append {p : List ℤ} {x : ℤ} (hx : x ∉ p) (f : ι → ℤ) :
    (Finset.univ.filter fun i => f i ∈ p ++ [x]).card =
      (Finset.univ.filter fun i => f i ∈ p).card + (Finset.univ.filter fun i => f i = x).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact hx (h2 ▸ h1)

private theorem inv_step {p q : List ℤ} {x : ℤ} {st : SweepState ι}
    (hcs : p ++ x :: q = sortAsc (eventCoords S).card (eventCoords S)) (hinv : Inv S p st) :
    Inv S (p ++ [x]) (sweepStep S x (!q.isEmpty) st) := by
  have hsort := pairwise_sortAsc (eventCoords S).card (eventCoords S)
  rw [← hcs, List.pairwise_append] at hsort
  have hpx : ∀ y ∈ p, y < x := fun y hy => hsort.2.2 y hy x List.mem_cons_self
  have hqx : ∀ y ∈ q, x < y := fun y hy => (List.pairwise_cons.mp hsort.2.1).1 y hy
  have hxp : x ∉ p := fun h => lt_irrefl _ (hpx x h)
  have hE : ∀ z ∈ eventCoords S, z ∈ p ∨ z = x ∨ z ∈ q := by
    intro z hz
    have := (mem_sortAsc le_rfl).mpr hz
    rw [← hcs] at this
    simpa using this
  obtain ⟨htree, hmarked, hins, hdel, hvis⟩ := hinv
  -- the new tree is the active set at `x`
  have hL : st.tree \ st.tree.filter (fun i => (S i).stop + 1 = x) ∪
      Finset.univ.filter (fun i => (S i).start = x) = active S x := by
    ext i
    have hb := (S i).start_le_stop
    have h1 := hE _ (start_mem_eventCoords (S := S) i)
    have h2 := hE _ (stop_add_one_mem_eventCoords (S := S) i)
    have h5 : (S i).start ∈ p → (S i).start < x := hpx _
    have h6 : (S i).stop + 1 ∈ p → (S i).stop + 1 < x := hpx _
    have h7 : (S i).start ∈ q → x < (S i).start := hqx _
    have h8 : (S i).stop + 1 ∈ q → x < (S i).stop + 1 := hqx _
    rw [mem_active]
    simp only [htree, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and, Segment.Covers]
    constructor
    · rintro (⟨⟨hs, hst⟩, hne⟩ | hs)
      · have hne' : (S i).stop + 1 ≠ x := fun h => hne ⟨⟨hs, hst⟩, h⟩
        rcases h2 with h2 | h2 | h2
        · exact absurd h2 hst
        · exact absurd h2 hne'
        · have := h5 hs; have := h8 h2; omega
      · omega
    · rintro ⟨hs, hst⟩
      rcases h1 with h1 | h1 | h1
      · refine Or.inl ⟨⟨h1, fun h => ?_⟩, fun h => ?_⟩
        · have := h6 h; omega
        · omega
      · exact Or.inr h1
      · have := h7 h1; omega
  have hend : st.tree.filter (fun i => (S i).stop + 1 = x) =
      Finset.univ.filter fun i => (S i).stop + 1 = x := by
    ext i
    have hb := (S i).start_le_stop
    simp only [htree, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨⟨?_, fun hm => hxp (h ▸ hm)⟩, h⟩
      rcases hE _ (start_mem_eventCoords (S := S) i) with h1 | h1 | h1
      · exact h1
      · omega
      · have := hqx _ h1; omega
  -- no segment is a top segment at `x` when no walk happens
  have hnotop : ∀ i, IsTopAt S x i → q ≠ [] := by
    intro i hi hq
    rcases hE _ (stop_add_one_mem_eventCoords (S := S) i) with h2 | h2 | h2
    · have := hpx _ h2; have := hi.1.2; omega
    · have := hi.1.2; omega
    · rw [hq] at h2; simp at h2
  have hmarked' : (Finset.univ.filter fun i => ∃ y ∈ p ++ [x], IsTopAt S y i) =
      st.marked ∪ Finset.univ.filter (IsTopAt S x) := by
    ext i
    simp [hmarked, or_and_right, exists_or]
  have hins' : st.inserts + (Finset.univ.filter fun i => (S i).start = x).card =
      (Finset.univ.filter fun i => (S i).start ∈ p ++ [x]).card := by
    rw [hins, card_filter_append hxp]
  have hdel' : st.deletes + (st.tree.filter fun i => (S i).stop + 1 = x).card =
      (Finset.univ.filter fun i => (S i).stop + 1 ∈ p ++ [x]).card := by
    rw [hdel, hend, card_filter_append hxp]
  have hlen : (p ++ [x]).length = p.length + 1 := by simp
  unfold sweepStep
  simp only []
  rw [hL]
  have hact : active S x = Finset.univ.filter fun i =>
      (S i).start ∈ p ++ [x] ∧ (S i).stop + 1 ∉ p ++ [x] := by
    ext i
    have hb := (S i).start_le_stop
    have h1 := hE _ (start_mem_eventCoords (S := S) i)
    have h2 := hE _ (stop_add_one_mem_eventCoords (S := S) i)
    have h5 : (S i).start ∈ p → (S i).start < x := hpx _
    have h6 : (S i).stop + 1 ∈ p → (S i).stop + 1 < x := hpx _
    have h7 : (S i).start ∈ q → x < (S i).start := hqx _
    have h8 : (S i).stop + 1 ∈ q → x < (S i).stop + 1 := hqx _
    rw [mem_active]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_append,
      List.mem_singleton, Segment.Covers]
    constructor
    · rintro ⟨hs, hst⟩
      refine ⟨?_, ?_⟩
      · rcases h1 with h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1
        · have := h7 h1; omega
      · rintro (h | h)
        · have := h6 h; omega
        · omega
    · rintro ⟨hs, hst⟩
      refine ⟨?_, ?_⟩
      · rcases hs with hs | hs
        · have := h5 hs; omega
        · omega
      · rcases h2 with h2 | h2 | h2
        · exact absurd (Or.inl h2) hst
        · exact absurd (Or.inr h2) hst
        · have := h8 h2; omega
  -- the case without a marking walk
  have hnowalk : Finset.univ.filter (IsTopAt S x) = ∅ → Inv S (p ++ [x])
      ⟨active S x, st.marked, st.inserts + (Finset.univ.filter fun i => (S i).start = x).card,
        st.deletes + (st.tree.filter fun i => (S i).stop + 1 = x).card, st.visits + 0⟩ := by
    intro h0
    refine ⟨hact, ?_, hins', hdel', ?_⟩
    · change st.marked = _
      rw [hmarked', h0, Finset.union_empty]
    · change st.visits + 0 ≤ st.marked.card + (p ++ [x]).length
      rw [hlen]
      omega
  by_cases hq : q = []
  · have hb : (!q.isEmpty) = false := by simp [hq]
    rw [hb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine hnowalk ?_
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun hi => hnotop i hi hq
  have hb : (!q.isEmpty) = true := by simpa using hq
  rw [hb]
  simp only [↓reduceIte]
  have hmemL : ∀ t, t ∈ byKeyDesc S (active S x).card (active S x) ↔ (S t).Covers x :=
    fun t => (mem_byKeyDesc le_rfl).trans mem_active
  have hpwL := pairwise_byKeyDesc (S := S) (active S x).card (active S x)
  cases hl : byKeyDesc S (active S x).card (active S x) with
  | nil =>
    simp only []
    refine hnowalk ?_
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hi
    have := (hmemL i).mpr hi.1
    rw [hl] at this
    simp at this
  | cons m l =>
    simp only []
    rw [hl] at hmemL hpwL
    have hmx : (S m).Covers x := (hmemL m).mp List.mem_cons_self
    have htop : ∀ t ∈ m :: l, (S t).score ≤ (S m).score := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact le_rfl
      · exact score_le_of_key_lt ((List.pairwise_cons.mp hpwL).1 t ht)
    have hwalk := markWalk_fst (S := S) (S m).score (m :: l) st.marked hpwL htop (by
      intro s hs hsl t ht hts hkey
      rw [hmarked] at hs ⊢
      obtain ⟨y, hyp, hy⟩ := (Finset.mem_filter.mp hs).2
      have hsx := (hmemL s).mp hsl
      have htx := (hmemL t).mp ht
      have hst := start_le_of_key_lt hkey hts
      have hyx := hpx y hyp
      have hty : (S t).Covers y := ⟨by have := hy.1.1; omega, by have := htx.2; omega⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hyp, hty,
        fun j hj => hts ▸ hy.2 j hj⟩)
    have htopset : (((m :: l).filter fun t => (S t).score = (S m).score).toFinset) =
        Finset.univ.filter (IsTopAt S x) := by
      ext t
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨htL, hts⟩
        refine ⟨(hmemL t).mp htL, fun j hj => ?_⟩
        rw [hts]
        exact htop j ((hmemL j).mpr hj)
      · intro ht
        exact ⟨(hmemL t).mpr ht.1, le_antisymm (htop t ((hmemL t).mpr ht.1)) (ht.2 m hmx)⟩
    refine ⟨hact, ?_, hins', hdel', ?_⟩
    · change (markWalk S (S m).score (m :: l) st.marked).1 = _
      rw [hmarked', hwalk, htopset]
    · change st.visits + (markWalk S (S m).score (m :: l) st.marked).2 ≤
        (markWalk S (S m).score (m :: l) st.marked).1.card + (p ++ [x]).length
      have h1 := markWalk_snd_le (S := S) (S m).score (m :: l) st.marked
      have h2 := Finset.card_sdiff_add_card_eq_card
        (subset_markWalk_fst (S := S) (S m).score (m :: l) st.marked)
      rw [hlen]
      omega

private theorem inv_sweepRun (q : List ℤ) :
    ∀ (p : List ℤ) (st : SweepState ι),
      p ++ q = sortAsc (eventCoords S).card (eventCoords S) → Inv S p st →
        Inv S (sortAsc (eventCoords S).card (eventCoords S)) (sweepRun S q st) := by
  induction q with
  | nil =>
    intro p st hp hinv
    simp only [List.append_nil] at hp
    subst hp
    exact hinv
  | cons x q ih =>
    intro p st hp hinv
    exact ih (p ++ [x]) _ (by simpa using hp) (inv_step hp hinv)

private theorem inv_sweep : Inv S (sortAsc (eventCoords S).card (eventCoords S)) (sweep S) :=
  inv_sweepRun _ [] _ (by simp) inv_nil

/-- **Lemmas 1 and 2: the sweep marks exactly the good segments.** For a finite linearly ordered
index type, the set of segments marked by `sweep S` is the set of segments of `S` that are not
redundant.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, Lemma 1 and Lemma 2, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem sweep_marked_eq_goodSet : (sweep S).marked = goodSet S := by
  rw [inv_sweep.2.1]
  ext i
  simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and,
    not_isRedundant_iff_exists_isTopAt, mem_sortAsc le_rfl]

/-- **The sweep inserts every segment once.** For a finite linearly ordered index type, the
number of insertions made by `sweep S` is the number of segments.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, runtime argument before Theorem 1,
<https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem sweep_inserts : (sweep S).inserts = Fintype.card ι := by
  rw [inv_sweep.2.2.1, ← Finset.card_univ]
  congr 1
  ext i
  simp [mem_sortAsc le_rfl, start_mem_eventCoords]

/-- **The sweep deletes every segment once.** For a finite linearly ordered index type, the
number of deletions made by `sweep S` is the number of segments.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, runtime argument before Theorem 1,
<https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem sweep_deletes : (sweep S).deletes = Fintype.card ι := by
  rw [inv_sweep.2.2.2.1, ← Finset.card_univ]
  congr 1
  ext i
  simp [mem_sortAsc le_rfl, stop_add_one_mem_eventCoords]

/-- **Total walk visits.** For a finite linearly ordered index type, the marking walks of
`sweep S` visit at most as many segments as there are good segments plus event coordinates.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, runtime argument before Theorem 1,
<https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem sweep_visits_le : (sweep S).visits ≤ (goodSet S).card + (eventCoords S).card := by
  have h := inv_sweep (S := S)
  have h1 := h.2.2.2.2
  rw [h.2.1] at h1
  have h2 := length_sortAsc_le (eventCoords S).card (eventCoords S)
  have h3 : (Finset.univ.filter fun i =>
      ∃ y ∈ sortAsc (eventCoords S).card (eventCoords S), IsTopAt S y i) = goodSet S := by
    rw [← sweep_marked_eq_goodSet, h.2.1]
  rw [h3] at h1
  omega

/-- **Theorem 1, charged form: the tree operations of the sweep cost `O(n log n)`.** For a finite
linearly ordered index type with `n` segments, charging each insertion, deletion and walk visit
of `sweep S` the amount `Nat.log 2 n + 1`, the total cost is at most
`5 * n * (Nat.log 2 n + 1)`. Sorting the event coordinates is not charged.

Source: C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm
for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756,
Section 2.2.3, Theorem 1, <https://doi.org/10.1093/bioinformatics/bty597>. -/
theorem sweepCost_le :
    sweepCost S ≤ 5 * Fintype.card ι * (Nat.log 2 (Fintype.card ι) + 1) := by
  have h1 := sweep_inserts (S := S)
  have h2 := sweep_deletes (S := S)
  have h3 := sweep_visits_le (S := S)
  have h4 : (goodSet S).card ≤ Fintype.card ι := Finset.card_le_univ _
  have h5 := card_eventCoords_le (S := S)
  unfold sweepCost
  exact Nat.mul_le_mul_right _ (by omega)

end SweepProofs

end MathlibExt.Algorithms.DominatedIntervalFilter
