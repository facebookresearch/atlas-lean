/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Indexing.MaximalRepeats
import Mathlib.Data.List.GetD

/-!
# Implicit compressed de Bruijn graph over a suffix-array index

Beller and Ohlebusch (2016) store the compressed de Bruijn graph of a pan-genome string `S`
without its strings: a node with string `ω` is the record `(len, lb, size, suffix_lb)` of the
length of `ω`, the suffix-array interval `[lb..lb + size - 1]` of `ω` (the rows of the suffix array
of `S` whose suffix starts with `ω`) and the first row `suffix_lb` of the interval of the
length-`k` suffix of `ω`, so that the occurrences of `ω` are `SA[lb], …, SA[lb + size - 1]`. For a
stop node, whose string ends with the sentinel `$` or a separator `#`, the source sets `suffix_lb`
to the row of the suffix that starts with that character instead; `nodeRecord` keeps the first row
of the interval of the length-`k` suffix for every node (`NodeRecord`). The construction from the
FM-index extends node strings to the left, and it decides whether the length-`k` prefix of an
extension `cω` is a right-maximal repeat with a bit vector `B_r`, which marks the first and the last
row of the interval of each right-maximal `k`-mer, and one rank query (Lemma 2).

Rows and positions are zero-based. The alphabet is linearly ordered, `SA = suffixArray S`
(`CSLibExt.Algorithms.Lean.DataStructures.SuffixArray`), and intervals are located by binary search
(`SuffixArraySearch.saSearch`). The left and right characters of occurrences are those of
`MaximalRepeats.leftChars` and `MaximalRepeats.rightChars`, with a virtual character before an
occurrence at position `0` and after one that ends `S`.

## Main results

* `IsLeftMaximal`, `IsRightMaximal`: left- and right-maximal repeats, both repeats
  (`IsLeftMaximal.two_le_length_occurrences`, `IsRightMaximal.two_le_length_occurrences`).
* `lb_le_and_lt_iff`: the interval `[lb, lb + size)` of the record of `ω` is the suffix-array
  interval of `ω`; `positions_nodeRecord_perm`: for nonempty `ω` the occurrence list
  `[SA[i] | lb ≤ i < lb + size]` of the record is a permutation of the occurrences of `ω` in `S`.
* `lb_le_and_lt_iff_backwardSearch`: for `S = t$` and a pattern over the letters of `t`, the same
  rows are found by backward search on the Burrows–Wheeler transform of `t`, the FM-index.
* `rightMaxBit_eq_true_iff`: `B_r[r] = 1` exactly when the suffix of row `r` is the
  lexicographically smallest or largest suffix of `S` that starts with a right-maximal repeat of
  length `k`.
* `exists_subinterval_iff`: for `k ≥ 1` and a word `x` with `|x| ≥ k` that occurs in `S`, the
  interval of `x` lies inside the interval of a right-maximal repeat of length `k` exactly when the
  length-`k` prefix of `x` is a right-maximal repeat.
* `not_exists_subinterval_iff` (Lemma 2): under the same hypotheses, with `i` the first row of the
  interval of `x`, that interval lies inside no such interval exactly when `rank_1(B_r, i)` is even
  and `B_r[i] = 0`.

## Not covered

No running time is claimed: `suffixArray` sorts with `List.mergeSort`, `rightMaxBit` decides
right-maximality from the occurrences, and `rank1` counts directly. The `O(n log σ)` construction
of the implicit graph from the wavelet tree of the Burrows–Wheeler transform, the `O(N log σ)`
construction of the explicit graph, the computation of the right-maximal `k`-mers from the LCP
array, the bit vector `B_l`, the node identifiers and Algorithms 1–4 are not formalized. The graph
and Lemma 1 are stated in `Domains.Biology.ComputationalBiology.PanGenomeCompressedDeBruijn`.

## References

* T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome
  analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20,
  <https://doi.org/10.1186/s13015-016-0083-7>.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.CompressedDeBruijnIndex

open Cslib.Algorithms.Lean.StringMatching
open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Bioinformatics.Indexing.MaximalRepeats
open Cslib.Bioinformatics.Indexing.SuffixArraySearch
open Cslib.Bioinformatics.Indexing

variable {σ : Type*}

/-! ### Left- and right-maximal repeats -/

section Maximal

variable [DecidableEq σ]

/-- **Left-maximal repeat.** For a finite string `S` over an alphabet `σ` with decidable equality,
a word `ω` is a left-maximal repeat of `S` when at least two distinct characters precede its
occurrences: the set `leftChars S ω` of the characters `S[p - 1]` over the zero-based occurrences
`p` of `ω` (with a virtual start character, here `none`, before an occurrence at `p = 0`) has
at least two elements. Such a word occurs at least twice
(`IsLeftMaximal.two_le_length_occurrences`), so it is a repeat.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Preliminaries" (left-maximal repeat, with `S[0] := $`). -/
def IsLeftMaximal (S ω : List σ) : Prop :=
  2 ≤ (leftChars S ω).card

/-- **Right-maximal repeat.** For a finite string `S` over an alphabet `σ` with decidable
equality, a word `ω` is a right-maximal repeat of `S` when at least two distinct characters follow
its occurrences: the set `rightChars S ω` of the characters `S[p + |ω|]` over the zero-based
occurrences `p` of `ω` (with a virtual end character, here `none`, after an occurrence that ends
`S`) has at least two elements. Such a word occurs at least twice
(`IsRightMaximal.two_le_length_occurrences`), so it is a repeat.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Preliminaries" (right-maximal repeat). -/
def IsRightMaximal (S ω : List σ) : Prop :=
  2 ≤ (rightChars S ω).card

instance (S ω : List σ) : Decidable (IsLeftMaximal S ω) := by
  unfold IsLeftMaximal
  infer_instance

instance (S ω : List σ) : Decidable (IsRightMaximal S ω) := by
  unfold IsRightMaximal
  infer_instance

/-- **A left-maximal repeat is a repeat.** For a finite string `S` and a word `ω`, if `ω` is a
left-maximal repeat of `S` then `ω` has at least two zero-based occurrences in `S`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Preliminaries". -/
theorem IsLeftMaximal.two_le_length_occurrences {S ω : List σ} (h : IsLeftMaximal S ω) :
    2 ≤ (occurrences ω S).length :=
  le_trans h ((List.toFinset_card_le _).trans (List.length_map _).le)

/-- **A right-maximal repeat is a repeat.** For a finite string `S` and a word `ω`, if `ω` is a
right-maximal repeat of `S` then `ω` has at least two zero-based occurrences in `S`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Preliminaries". -/
theorem IsRightMaximal.two_le_length_occurrences {S ω : List σ} (h : IsRightMaximal S ω) :
    2 ≤ (occurrences ω S).length :=
  le_trans h ((List.toFinset_card_le _).trans (List.length_map _).le)

end Maximal

-- A word of length `k` starts `x` exactly when `x` has at least `k` letters and its first `k`
-- letters are that word.
private theorem prefix_iff_take_eq {τ : Type*} {u x : List τ} {k : ℕ} (hu : u.length = k) :
    u <+: x ↔ k ≤ x.length ∧ x.take k = u := by
  subst hu
  constructor
  · intro h
    exact ⟨h.length_le, (List.prefix_iff_eq_take.mp h).symm⟩
  · rintro ⟨-, h⟩
    rw [← h]
    exact List.take_prefix _ _

private theorem ne_nil_of_length {τ : Type*} {k : ℕ} (hk : 1 ≤ k) {u : List τ}
    (hu : u.length = k) : u ≠ [] := by
  rintro rfl
  simp at hu
  omega

-- Over `WithBot`, a pattern starts a text followed by the sentinel `⊥` exactly when it starts the
-- text.
private theorem map_coe_prefix_append_bot_iff {α : Type*} (P u : List α) :
    P.map ((↑) : α → WithBot α) <+: u.map (↑) ++ [⊥] ↔ P <+: u := by
  induction u generalizing P with
  | nil => cases P <;> simp
  | cons a u ih =>
    cases P with
    | nil => simp
    | cons c P => simpa using and_congr Iff.rfl (ih P)

/-! ### Suffix-array intervals and the implicit node record -/

section Index

variable [LinearOrder σ]

/-- **Suffix of a suffix-array row.** For a finite string `S` over a linearly ordered alphabet and
a zero-based row `r`, the suffix `S[SA[r]..]` of `S` at the position `SA[r]` stored in row `r` of
the suffix array `SA = suffixArray S`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Preliminaries" (the suffix `S_{SA[i]}` of row `i`). -/
def rowSuffix (S : List σ) (r : ℕ) : List σ :=
  suffix S ((suffixArray S).getD r 0)

/-- **Implicit node record.** The four components `(len, lb, size, suffix_lb)` that the implicit
representation stores for a node of the compressed de Bruijn graph: the length `len` of its
string `ω`, the left boundary `lb` and the size `size` of the suffix-array interval
`[lb..lb + size - 1]` of `ω`, and the left boundary `suffix_lb` of the interval of the length-`k`
suffix of `ω`. The source makes one exception: for a stop node, whose string ends with the sentinel
`$` or a separator `#`, it sets `suffix_lb` to the row of the suffix that starts with that
character, so Fig. 3 lists the stop node `CG$` of `ACTACGTACGTACG$` as `(3, 6, 1, 1)` (one-based
rows). `nodeRecord` uses the interval of the length-`k` suffix for every node.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph" (the node form `(len, lb, size, suffix_lb)`, Fig. 3). -/
structure NodeRecord where
  /-- The length of the node string. -/
  len : ℕ
  /-- The left boundary of the suffix-array interval of the node string. -/
  lb : ℕ
  /-- The size of the suffix-array interval of the node string. -/
  size : ℕ
  /-- The left boundary of the suffix-array interval of the length-`k` suffix. -/
  suffixLb : ℕ
deriving DecidableEq, Repr

/-- **Implicit record of a node string.** For an order `k`, a finite string `S` over a linearly
ordered alphabet and a node string `ω`, the record `(|ω|, lb, size, suffix_lb)` in which
`[lb, lb + size)` is the zero-based suffix-array interval of `ω` (the rows whose suffix starts with
`ω`, located by binary search, `saSearch`) and `suffix_lb` is the first row of the interval of the
length-`k` suffix of `ω`. For a stop node the source takes instead the row of the sentinel or
separator that ends its string (`NodeRecord`).

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph" (the components `len`, `lb`, `size`, `suffix_lb`). -/
def nodeRecord (k : ℕ) (S ω : List σ) : NodeRecord where
  len := ω.length
  lb := (saSearch S ω).1
  size := (saSearch S ω).2 - (saSearch S ω).1
  suffixLb := (saSearch S (ω.drop (ω.length - k))).1

/-- **Occurrence list of a record.** For a finite string `S` over a linearly ordered alphabet and
an implicit node record `R`, the list `[SA[lb], SA[lb + 1], …, SA[lb + size - 1]]` of the text
positions stored in the rows of the interval `[lb, lb + size)` of `R` (zero-based rows).

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph" (the list `[SA[i] | lb ≤ i ≤ lb + size - 1]`). -/
def positions (S : List σ) (R : NodeRecord) : List ℕ :=
  (List.range R.size).map fun i => (suffixArray S).getD (R.lb + i) 0

private theorem getD_suffixArray_lt {S : List σ} {r : ℕ} (hr : r < S.length) :
    (suffixArray S).getD r 0 < S.length := by
  have hr' : r < (suffixArray S).length := by rwa [suffixArray_length]
  rw [List.getD_eq_getElem _ _ hr']
  exact mem_suffixArray_iff.mp (List.getElem_mem hr')

-- A nonempty word that occurs at `p` is a prefix of the suffix of the row that stores `p`.
private theorem exists_row_of_matchAt {S ω : List σ} {p : ℕ} (hω : ω ≠ []) (h : MatchAt ω S p) :
    ∃ r < S.length, (suffixArray S).getD r 0 = p ∧ ω <+: rowSuffix S r := by
  have hp : p < S.length := by
    by_contra hp
    have hd : S.drop p = [] := List.drop_eq_nil_of_le (by omega)
    have h2 := h.2
    rw [hd] at h2
    exact hω (List.prefix_nil.mp h2)
  obtain ⟨r, hr, hrp⟩ := exists_getD_suffixArray_eq hp
  exact ⟨r, hr, hrp, by rw [rowSuffix, hrp]; exact h.2⟩

/-- **Rows of the interval of a record.** For an order `k`, a finite string `S` over a linearly
ordered alphabet, a word `ω` and a zero-based row `r < |S|`, the row `r` lies in the interval
`[lb, lb + size)` of the record of `ω` exactly when the suffix of row `r` starts with `ω`: the
interval is the suffix-array interval of `ω`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph" (`[lb..lb + size - 1]` is the `ω`-interval). -/
theorem lb_le_and_lt_iff {k : ℕ} {S ω : List σ} {r : ℕ} (hr : r < S.length) :
    (nodeRecord k S ω).lb ≤ r ∧ r < (nodeRecord k S ω).lb + (nodeRecord k S ω).size ↔
      ω <+: rowSuffix S r := by
  have hb := saSearch_bounds S ω
  simp only [nodeRecord]
  rw [Nat.add_sub_cancel' hb.1]
  exact saSearch_spec S ω r hr

/-- **The record lists exactly the occurrences.** For an order `k`, a finite string `S` over a
linearly ordered alphabet, a nonempty word `ω` and a zero-based position `p`, the position `p` is
in the occurrence list `[SA[i] | lb ≤ i < lb + size]` of the record of `ω` exactly when `ω` occurs
in `S` at `p`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph" (the list of all positions at which `ω` occurs). -/
theorem mem_positions_nodeRecord_iff {k : ℕ} {S ω : List σ} (hω : ω ≠ []) {p : ℕ} :
    p ∈ positions S (nodeRecord k S ω) ↔ MatchAt ω S p := by
  have hb := saSearch_bounds S ω
  constructor
  · intro h
    simp only [positions, List.mem_map, List.mem_range] at h
    obtain ⟨i, hi, rfl⟩ := h
    simp only [nodeRecord] at hi ⊢
    have hr : (saSearch S ω).1 + i < S.length := by omega
    have hrow := (lb_le_and_lt_iff (k := k) (ω := ω) hr).mp
      ⟨by simp [nodeRecord], by simp only [nodeRecord]; omega⟩
    exact ⟨(getD_suffixArray_lt hr).le, hrow⟩
  · intro h
    obtain ⟨r, hr, hrp, hrow⟩ := exists_row_of_matchAt hω h
    have hin := (lb_le_and_lt_iff (k := k) hr).mpr hrow
    simp only [positions, List.mem_map, List.mem_range]
    exact ⟨r - (nodeRecord k S ω).lb, by omega, by rw [Nat.add_sub_cancel' hin.1, hrp]⟩

/-- **The occurrence list of a record has no repetitions.** For an order `k`, a finite string `S`
over a linearly ordered alphabet and a word `ω`, the occurrence list of the record of `ω` lists
each position at most once.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph" (the list of all positions at which `ω` occurs). -/
theorem positions_nodeRecord_nodup (k : ℕ) (S ω : List σ) :
    (positions S (nodeRecord k S ω)).Nodup := by
  have hb := saSearch_bounds S ω
  have hlen : (suffixArray S).length = S.length := suffixArray_length S
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj hij
  simp only [List.mem_range, nodeRecord] at hi hj hij
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hij
  have := (List.Nodup.getElem_inj_iff (suffixArray_nodup S)).mp hij
  omega

/-- **The occurrence list of a record is the list of occurrences.** For an order `k`, a finite
string `S` over a linearly ordered alphabet and a nonempty word `ω`, the occurrence list
`[SA[i] | lb ≤ i < lb + size]` of the record of `ω` is a permutation of the increasing list of the
zero-based occurrences of `ω` in `S`; in particular `size` is the number of occurrences.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Compressed de Bruijn graph" (the positions of `ω` are `[SA[i] | lb ≤ i ≤ lb + size - 1]`). -/
theorem positions_nodeRecord_perm {k : ℕ} {S ω : List σ} (hω : ω ≠ []) :
    (positions S (nodeRecord k S ω)).Perm (occurrences ω S) := by
  refine (List.perm_ext_iff_of_nodup (positions_nodeRecord_nodup k S ω)
    (List.nodup_range.filter _)).mpr fun p => ?_
  rw [mem_positions_nodeRecord_iff hω]
  exact (mem_occurrences_iff ω S p).symm

/-- **FM-index rows of a node string.** For an order `k`, a text `t` over a linearly ordered
alphabet with the sentinel `⊥` appended (`S = t$`), a pattern `P` and a zero-based row `r ≤ |t|`,
the row `r` lies in the interval `[lb, lb + size)` of the record of `P` exactly when it lies in
the interval `[sp, ep)` that backward search computes for `P` on the Burrows–Wheeler transform of
`t`: the suffix-array interval of a node string is read off the FM-index.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Preliminaries" (backward search returns the `cω`-interval) and section "Operations on the
compressed de Bruijn graph". -/
theorem lb_le_and_lt_iff_backwardSearch {α : Type*} [LinearOrder α] (k : ℕ) (t P : List α)
    {r : ℕ} (hr : r < t.length + 1) :
    (nodeRecord k (BWT.withSentinel t) (P.map (↑))).lb ≤ r ∧
        r < (nodeRecord k (BWT.withSentinel t) (P.map (↑))).lb +
          (nodeRecord k (BWT.withSentinel t) (P.map (↑))).size ↔
      (BWT.backwardSearch (BWT.bwt t) P).1 ≤ r ∧ r < (BWT.backwardSearch (BWT.bwt t) P).2 := by
  rw [lb_le_and_lt_iff (by rwa [SuffixArrayBWT.length_withSentinel]),
    SuffixArrayBWT.backwardSearch_iff_prefix t P r hr, rowSuffix,
    SuffixArrayBWT.suffix_withSentinel t _ (SuffixArrayBWT.getD_suffixArray_le t hr)]
  exact map_coe_prefix_append_bot_iff P _

/-! ### The bit vector `B_r` and the rank test -/

/-- **`k`-mer of a suffix-array row.** For an order `k`, a finite string `S` over a linearly
ordered alphabet and a zero-based row `r`, the first `k` letters of the suffix of row `r` (all of
it when it is shorter).

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Computation of right-maximal k-mers and node identifiers" (the `k`-mer
`S[SA[i]..SA[i] + k - 1]` of row `i`). -/
def rowKmer (k : ℕ) (S : List σ) (r : ℕ) : List σ :=
  (rowSuffix S r).take k

/-- **Bit `B_r[r]`.** For an order `k`, a finite string `S` over a linearly ordered alphabet and a
zero-based row `r`, the bit is set when the suffix of row `r` has at least `k` letters, its
length-`k` prefix `u` is a right-maximal repeat of `S`, and `r` is the first or the last row of
the suffix-array interval `[sp, ep)` of `u` (`r = sp` or `r + 1 = ep`, with the interval located
by `saSearch`). By `rightMaxBit_eq_true_iff` the last condition says that the suffix of row `r` is
the lexicographically smallest or the lexicographically largest suffix of `S` that starts with
`u`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Computation of right-maximal k-mers and node identifiers" (the bit vector `B_r`). -/
def rightMaxBit (k : ℕ) (S : List σ) (r : ℕ) : Bool :=
  decide (k ≤ (rowSuffix S r).length ∧ IsRightMaximal S (rowKmer k S r) ∧
    (r = (saSearch S (rowKmer k S r)).1 ∨ r + 1 = (saSearch S (rowKmer k S r)).2))

/-- **Bit vector `B_r`.** For an order `k` and a finite string `S` over a linearly ordered
alphabet, the bits `B_r[0], …, B_r[|S| - 1]` of `rightMaxBit` over the zero-based rows of the
suffix array of `S`: a one marks each boundary row of the suffix-array interval of a right-maximal
`k`-mer.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Computation of right-maximal k-mers and node identifiers" (the bit vector `B_r`). -/
def rightMaxBits (k : ℕ) (S : List σ) : List Bool :=
  (List.range S.length).map (rightMaxBit k S)

/-- **Rank query `rank_1`.** For a bit vector `B` and a zero-based position `i`, the number of
ones among `B[0], …, B[i]`, the position `i` included: the bit-vector form of `BWT.rank`, which
counts a letter before a row.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Preliminaries" (`rank_1(B, i)`, the number of ones in `B` up to and including position `i`). -/
def rank1 (B : List Bool) (i : ℕ) : ℕ :=
  (B.take (i + 1)).count true

private theorem length_rowKmer {k : ℕ} {S : List σ} {r : ℕ}
    (h : k ≤ (rowSuffix S r).length) : (rowKmer k S r).length = k := by
  simp [rowKmer, h]

private theorem rowKmer_prefix (k : ℕ) (S : List σ) (r : ℕ) : rowKmer k S r <+: rowSuffix S r :=
  List.take_prefix _ _

-- The interval of a nonempty right-maximal repeat has at least two rows.
private theorem add_two_le_of_isRightMaximal {S u : List σ} (hu : u ≠ [])
    (h : IsRightMaximal S u) : (saSearch S u).1 + 2 ≤ (saSearch S u).2 := by
  obtain ⟨c₁, h₁, c₂, h₂, hne⟩ := Finset.one_lt_card.mp
    (show 1 < (rightChars S u).card by unfold IsRightMaximal at h; omega)
  obtain ⟨p₁, hp₁, rfl⟩ := mem_rightChars.mp h₁
  obtain ⟨p₂, hp₂, rfl⟩ := mem_rightChars.mp h₂
  have hp : p₁ ≠ p₂ := fun e => hne (by rw [e])
  obtain ⟨r₁, hr₁, hrp₁, hw₁⟩ := exists_row_of_matchAt hu hp₁
  obtain ⟨r₂, hr₂, hrp₂, hw₂⟩ := exists_row_of_matchAt hu hp₂
  have hr : r₁ ≠ r₂ := fun e => hp (by rw [← hrp₁, ← hrp₂, e])
  have i₁ := (saSearch_spec S u r₁ hr₁).mpr hw₁
  have i₂ := (saSearch_spec S u r₂ hr₂).mpr hw₂
  omega

private theorem getD_rightMaxBits {k : ℕ} {S : List σ} {r : ℕ} (hr : r < S.length) :
    (rightMaxBits k S).getD r false = rightMaxBit k S r := by
  simp [rightMaxBits, List.getD_eq_getElem?_getD, List.getElem?_range hr]

private theorem rank1_zero (B : List Bool) : rank1 B 0 = (B.getD 0 false).toNat := by
  cases B with
  | nil => rfl
  | cons b B => cases b <;> rfl

private theorem rank1_succ (B : List Bool) (i : ℕ) :
    rank1 B (i + 1) = rank1 B i + (B.getD (i + 1) false).toNat := by
  unfold rank1
  rw [List.take_add_one (i := i + 1), List.count_append]
  congr 1
  rcases h : B[i + 1]? with _ | b
  · simp [List.getD_eq_getElem?_getD, h]
  · cases b <;> simp [List.getD_eq_getElem?_getD, h]

-- Row `r` lies in the interval of a right-maximal `k`-mer and is not its last row.
private def InInterior (k : ℕ) (S : List σ) (r : ℕ) : Prop :=
  k ≤ (rowSuffix S r).length ∧ IsRightMaximal S (rowKmer k S r) ∧
    r + 1 ≠ (saSearch S (rowKmer k S r)).2

-- If row `r` lies in the interval of the right-maximal `k`-mer of row `r` and is not its last
-- row, the next row has the same `k`-mer.
private theorem rowKmer_succ_eq {k : ℕ} {S : List σ} {r : ℕ} (hr : r + 1 < S.length)
    (hA : k ≤ (rowSuffix S r).length) (hne : r + 1 ≠ (saSearch S (rowKmer k S r)).2) :
    k ≤ (rowSuffix S (r + 1)).length ∧ rowKmer k S (r + 1) = rowKmer k S r := by
  have hin := (saSearch_spec S (rowKmer k S r) r (by omega)).mpr (rowKmer_prefix k S r)
  have hrow : rowKmer k S r <+: rowSuffix S (r + 1) :=
    (saSearch_spec S _ (r + 1) hr).mp ⟨by omega, by omega⟩
  exact (prefix_iff_take_eq (length_rowKmer hA)).mp hrow

-- The parity of `rank_1(B_r, r)` records whether row `r` is an interior row of a right-maximal
-- `k`-mer interval.
private theorem odd_rank1_iff {k : ℕ} (hk : 1 ≤ k) (S : List σ) :
    ∀ r, r < S.length → (Odd (rank1 (rightMaxBits k S) r) ↔ InInterior k S r) := by
  intro r
  induction r with
  | zero =>
    intro hr
    rw [rank1_zero, getD_rightMaxBits hr]
    by_cases hA : k ≤ (rowSuffix S 0).length ∧ IsRightMaximal S (rowKmer k S 0)
    · obtain ⟨hA, hR⟩ := hA
      have hin := (saSearch_spec S (rowKmer k S 0) 0 hr).mpr (rowKmer_prefix k S 0)
      have h2 := add_two_le_of_isRightMaximal (ne_nil_of_length hk (length_rowKmer hA)) hR
      have hbit : rightMaxBit k S 0 = true := by
        simp only [rightMaxBit, decide_eq_true_eq]
        exact ⟨hA, hR, Or.inl (by omega)⟩
      rw [hbit, Bool.toNat_true]
      exact iff_of_true odd_one ⟨hA, hR, by omega⟩
    · have hbit : rightMaxBit k S 0 = false := by
        simp only [rightMaxBit, decide_eq_false_iff_not]
        exact fun h => hA ⟨h.1, h.2.1⟩
      rw [hbit, Bool.toNat_false]
      exact iff_of_false Nat.not_odd_zero fun h => hA ⟨h.1, h.2.1⟩
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    rw [rank1_succ, getD_rightMaxBits hr]
    by_cases hA : k ≤ (rowSuffix S (r + 1)).length ∧ IsRightMaximal S (rowKmer k S (r + 1))
    · obtain ⟨hA, hR⟩ := hA
      have hin := (saSearch_spec S (rowKmer k S (r + 1)) (r + 1) hr).mpr
        (rowKmer_prefix k S (r + 1))
      have h2 := add_two_le_of_isRightMaximal (ne_nil_of_length hk (length_rowKmer hA)) hR
      by_cases hsp : (saSearch S (rowKmer k S (r + 1))).1 ≤ r
      · have hrow : rowKmer k S (r + 1) <+: rowSuffix S r :=
          (saSearch_spec S _ r (by omega)).mp ⟨hsp, by omega⟩
        obtain ⟨hAr, hkr⟩ := (prefix_iff_take_eq (length_rowKmer hA)).mp hrow
        change rowKmer k S r = rowKmer k S (r + 1) at hkr
        have hodd : Odd (rank1 (rightMaxBits k S) r) :=
          ih.mpr ⟨hAr, hkr ▸ hR, by rw [hkr]; omega⟩
        by_cases hend : r + 1 + 1 = (saSearch S (rowKmer k S (r + 1))).2
        · have hbit : rightMaxBit k S (r + 1) = true := by
            simp only [rightMaxBit, decide_eq_true_eq]
            exact ⟨hA, hR, Or.inr hend⟩
          rw [hbit, Bool.toNat_true, Nat.odd_add_one]
          exact iff_of_false (not_not.mpr hodd) fun h => h.2.2 hend
        · have hbit : rightMaxBit k S (r + 1) = false := by
            simp only [rightMaxBit, decide_eq_false_iff_not, not_and, not_or]
            exact fun _ _ => ⟨by omega, hend⟩
          rw [hbit, Bool.toNat_false, Nat.add_zero]
          exact iff_of_true hodd ⟨hA, hR, hend⟩
      · have hnot : ¬Odd (rank1 (rightMaxBits k S) r) := by
          rw [ih]
          rintro ⟨hAr, -, hne⟩
          obtain ⟨-, heq⟩ := rowKmer_succ_eq hr hAr hne
          have hin' := (saSearch_spec S (rowKmer k S r) r (by omega)).mpr (rowKmer_prefix k S r)
          rw [← heq] at hin'
          omega
        have hbit : rightMaxBit k S (r + 1) = true := by
          simp only [rightMaxBit, decide_eq_true_eq]
          exact ⟨hA, hR, Or.inl (by omega)⟩
        rw [hbit, Bool.toNat_true, Nat.odd_add_one]
        exact iff_of_true hnot ⟨hA, hR, by omega⟩
    · have hbit : rightMaxBit k S (r + 1) = false := by
        simp only [rightMaxBit, decide_eq_false_iff_not]
        exact fun h => hA ⟨h.1, h.2.1⟩
      rw [hbit, Bool.toNat_false, Nat.add_zero, ih]
      refine iff_of_false ?_ fun h => hA ⟨h.1, h.2.1⟩
      rintro ⟨hAr, hRr, hne⟩
      obtain ⟨hA', heq⟩ := rowKmer_succ_eq hr hAr hne
      exact hA ⟨hA', heq ▸ hRr⟩

-- A word of length at least `k ≥ 1` that occurs in `S` starts the suffix of the first row of
-- its interval, and that row is a row of the suffix array.
private theorem first_row {k : ℕ} {S x : List σ} (hk : 1 ≤ k) (hx : k ≤ x.length)
    (hocc : x <:+: S) :
    (saSearch S x).1 < S.length ∧ x <+: rowSuffix S (saSearch S x).1 := by
  obtain ⟨p, hp⟩ := (exists_matchAt_iff_isInfix x S).mpr hocc
  have hne : x ≠ [] := by
    rintro rfl
    simp at hx
    omega
  obtain ⟨r, hr, -, hrow⟩ := exists_row_of_matchAt hne hp
  have hin := (saSearch_spec S x r hr).mpr hrow
  have hb := saSearch_bounds S x
  exact ⟨by omega, (saSearch_spec S x _ (by omega)).mp ⟨le_rfl, by omega⟩⟩

/-- **Bit `B_r[r]` at the boundary rows.** For an order `k`, a finite string `S` over a linearly
ordered alphabet and a zero-based row `r < |S|`, the bit `B_r[r]` is set exactly when some
right-maximal repeat `u` of length `k` starts the suffix of row `r` and that suffix is the
lexicographically smallest suffix of `S` starting with `u` (no earlier row starts with `u`) or the
lexicographically largest one (no later row starts with `u`).

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Computation of right-maximal k-mers and node identifiers" (definition of `B_r`). -/
theorem rightMaxBit_eq_true_iff {k : ℕ} {S : List σ} {r : ℕ} (hr : r < S.length) :
    rightMaxBit k S r = true ↔ ∃ u, u.length = k ∧ IsRightMaximal S u ∧ u <+: rowSuffix S r ∧
      ((∀ r' < r, ¬u <+: rowSuffix S r') ∨ ∀ r' < S.length, r < r' → ¬u <+: rowSuffix S r') := by
  constructor
  · intro h
    simp only [rightMaxBit, decide_eq_true_eq] at h
    obtain ⟨hA, hR, hb⟩ := h
    refine ⟨rowKmer k S r, length_rowKmer hA, hR, rowKmer_prefix k S r, ?_⟩
    rcases hb with hb | hb
    · refine Or.inl fun r' hr' hp => ?_
      have := (saSearch_spec S _ r' (by omega)).mpr hp
      omega
    · refine Or.inr fun r' hr' hlt hp => ?_
      have := (saSearch_spec S _ r' hr').mpr hp
      omega
  · rintro ⟨u, hlen, hR, hp, hb⟩
    obtain ⟨hA, hku⟩ := (prefix_iff_take_eq hlen).mp hp
    change rowKmer k S r = u at hku
    simp only [rightMaxBit, decide_eq_true_eq, hku]
    refine ⟨hA, hR, ?_⟩
    have hin := (saSearch_spec S u r hr).mpr hp
    have hbd := saSearch_bounds S u
    rcases hb with hb | hb
    · refine Or.inl (le_antisymm ?_ hin.1)
      by_contra hlt
      exact hb _ (by omega) ((saSearch_spec S u _ (by omega)).mp ⟨le_rfl, by omega⟩)
    · refine Or.inr (le_antisymm (by omega) ?_)
      by_contra hlt
      exact hb (r + 1) (by omega) (by omega) ((saSearch_spec S u _ (by omega)).mp
        ⟨by omega, by omega⟩)

/-- **Inside a right-maximal `k`-mer interval.** For an order `k ≥ 1`, a finite string `S` over a
linearly ordered alphabet and a word `x` with `|x| ≥ k` that occurs in `S`, the suffix-array
interval of `x` is a subinterval of the interval of some right-maximal repeat `u` of length `k`
(every row whose suffix starts with `x` starts with `u`) exactly when the length-`k` prefix of `x`
is a right-maximal repeat of `S`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section
"Construction of the space-efficient representation" (the length-`k` prefix of `cω` is a
right-maximal repeat if and only if the `cω`-interval is a subinterval of a right-maximal `k`-mer
interval). -/
theorem exists_subinterval_iff {k : ℕ} {S x : List σ} (hk : 1 ≤ k) (hx : k ≤ x.length)
    (hocc : x <:+: S) :
    (∃ u, u.length = k ∧ IsRightMaximal S u ∧
        ∀ r < S.length, x <+: rowSuffix S r → u <+: rowSuffix S r) ↔
      IsRightMaximal S (x.take k) := by
  constructor
  · rintro ⟨u, hlen, hR, hsub⟩
    obtain ⟨hi, hxi⟩ := first_row hk hx hocc
    have hu := hsub _ hi hxi
    have hxk : x.take k <+: rowSuffix S (saSearch S x).1 := (List.take_prefix k x).trans hxi
    have hlk : (x.take k).length = k := by simp [hx]
    have : u = x.take k :=
      (List.prefix_of_prefix_length_le hu hxk (by omega)).eq_of_length (by omega)
    exact this ▸ hR
  · intro hR
    exact ⟨x.take k, by simp [hx], hR, fun r _ hr => (List.take_prefix k x).trans hr⟩

/-- **The rank test for right-maximality (Lemma 2).** For an order `k ≥ 1`, a finite string `S`
over a linearly ordered alphabet and a word `x` with `|x| ≥ k` that occurs in `S`, let `i` be the
first row of the suffix-array interval of `x` (zero-based). The interval of `x` is not a
subinterval of the interval of any right-maximal repeat of length `k` exactly when
`rank_1(B_r, i)` is even and `B_r[i] = 0`.

Source: T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for
pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, Lemma 2. -/
theorem not_exists_subinterval_iff {k : ℕ} {S x : List σ} (hk : 1 ≤ k) (hx : k ≤ x.length)
    (hocc : x <:+: S) :
    (¬∃ u, u.length = k ∧ IsRightMaximal S u ∧
        ∀ r < S.length, x <+: rowSuffix S r → u <+: rowSuffix S r) ↔
      Even (rank1 (rightMaxBits k S) (saSearch S x).1) ∧
        (rightMaxBits k S).getD (saSearch S x).1 false = false := by
  rw [exists_subinterval_iff hk hx hocc]
  obtain ⟨hi, hxi⟩ := first_row hk hx hocc
  have hlk : (x.take k).length = k := by simp [hx]
  obtain ⟨hA, hkm⟩ := (prefix_iff_take_eq hlk).mp ((List.take_prefix k x).trans hxi)
  change rowKmer k S (saSearch S x).1 = x.take k at hkm
  rw [getD_rightMaxBits hi, ← Nat.not_odd_iff_even, odd_rank1_iff hk S _ hi]
  unfold InInterior
  rw [hkm]
  by_cases hR : IsRightMaximal S (x.take k)
  · refine iff_of_false (not_not.mpr hR) ?_
    rintro ⟨hint, hbit⟩
    by_cases hend : (saSearch S x).1 + 1 = (saSearch S (x.take k)).2
    · simp only [rightMaxBit, hkm, decide_eq_false_iff_not] at hbit
      exact hbit ⟨hA, hR, Or.inr hend⟩
    · exact hint ⟨hA, hR, hend⟩
  · refine iff_of_true hR ⟨fun h => hR h.2.1, ?_⟩
    simp only [rightMaxBit, hkm, decide_eq_false_iff_not]
    exact fun h => hR h.2.1

end Index

end Cslib.Bioinformatics.Assembly.CompressedDeBruijnIndex
