/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.CompactedDeBruijn
public import CSLibExt.Bioinformatics.Assembly.KmerEvaluation
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.List.DropRight
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Canonical maximal unitigs as a spectrum-preserving string set

Cracco and Tomescu define the maximal unitigs of a multiset `R` of strings without drawing a de
Bruijn graph: a set `U` of strings is the set of canonical maximal unitigs of `R` for a `k`-mer size
`k ≥ 2` and an abundance threshold `a ≥ 1` when four conditions on occurrence counts hold
(Definition 1, `IsCanonicalMaximalUnitigSet`). Strings are lists over an alphabet `α` (for DNA,
`{A, C, G, T}`), `occ x R` counts the occurrences of `x` in the strings of `R`, overlapping ones
separately, and `c : α → α` is the complement of letters (for DNA, `A ↔ T` and `C ↔ G`), so that
`(x.map c).reverse` is the reverse complement `x⁻¹` of `x`. The canonical count `occCn c x R` adds
the occurrences of `x⁻¹` when `x⁻¹ ≠ x`, `appCn c x R = min 1 (occCn c x R)`, and `ends j U` is the
set of length-`j` prefixes and suffixes of the strings of `U`. The conditions are:

- (0) every `x ∈ U` has `|x| ≥ k`, and `x ≠ y⁻¹` for all `x, y ∈ U`;
- (1) for every string `q` of length `k`, `a ≤ occCn c q R` if and only if `1 ≤ occCn c q U`;
- (2) for every string `q` of length `k - 1` with `1 < occCn c q U`, `q` and `q⁻¹` occur in
  strings of `U` only as a prefix or a suffix (`OnlyAtEnds`);
- (3) for every `q ∈ ends (k - 1) U`, `∑ b, appCn c (q ++ [b]) U ≠ 1` or
  `∑ b, appCn c (b :: q) U ≠ 1`.

`IsMaximalUnitigSet` is the same definition without reverse complements, with `occ` and
`app x R = min 1 (occ x R)` in place of `occCn` and `appCn` and without the reverse-complement
clause of condition 0; for `a = 1` it is the string-centric definition of maximal unitigs that the
source gives before Definition 1. It is compared with the unitigs of the de Bruijn graph of the set
`solidKmers k a R` of `k`-mers occurring at least `a` times in `R`, as
`Cslib.Bioinformatics.Assembly.CompactedDeBruijn` defines them: lists of `k`-mers whose consecutive
members are forced steps, maximal for extension at either end.

## Main results

* `forced_iff`: a forced step `u → v` between `k`-mers is a pair of consecutive edges of the
  edge-centric de Bruijn graph through the node `u.tail`, which has in- and out-degree one, as the
  internal nodes of a unitig in the source.
* `isMaximalUnitigSet_iff`: for `k ≥ 2` and `a ≥ 1`, `U` satisfies `IsMaximalUnitigSet k a R U`
  exactly when no unitig of `solidKmers k a R` is circular and `U` is the set of strings spelled by
  its unitigs. The clause on circular unitigs corrects the source, which overlooks isolated cycles.
* `occ_eq_one_of_isMaximalUnitigSet`: such a `U` contains every solid `k`-mer exactly once.
* `eq_of_isMaximalUnitigSet`: at most one set satisfies the conditions.
* `exists_mem_kmers_iff_of_isCanonicalMaximalUnitigSet`: under Definition 1, a `k`-mer or its
  reverse complement occurs in `U` exactly when its canonical count in `R` reaches `a`, so `U`
  is a spectrum-preserving string set for the solid canonical `k`-mers.

## Notes

* The alphabet is any finite type with decidable equality, and the complement any map `c`; the
  reverse complement `(x.map c).reverse` is `BidirectedDeBruijn.rc c x`, written out here so that
  this module does not import the bidirected construction.
* Occurrences are counted in the multiset of `k`-mers `KmerEvaluation.kmerMultiset`, the
  windows `DeBruijn.kmers` of the strings with multiplicity.
* The comparison of Definition 1 with the bidirected de Bruijn graph and the GGCAT construction
  algorithm are not formalized here.

## References

* A. Cracco, A. I. Tomescu, "Extremely fast construction and querying of compacted and colored de
  Bruijn graphs with GGCAT", Genome Research 33(7) (2023) 1198-1207, doi:10.1101/gr.277615.122,
  PMC10538363, Methods (Preliminaries and Definition 1).
-/

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.CanonicalMaximalUnitigs

open Cslib.Bioinformatics.Assembly.DeBruijn Cslib.Bioinformatics.Assembly.CompactedDeBruijn

variable {α : Type*}

section Helpers

private theorem length_kmers (n : ℕ) (s : List α) : (kmers n s).length = s.length + 1 - n := by
  simp [kmers]

private theorem getElem_kmers (n : ℕ) (s : List α) (i : ℕ) (hi : i < (kmers n s).length) :
    (kmers n s)[i] = (s.drop i).take n := by
  simp [kmers]

private theorem mem_kmers {n : ℕ} {s w : List α} :
    w ∈ kmers n s ↔ ∃ i, i + n ≤ s.length ∧ (s.drop i).take n = w := by
  simp only [kmers, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩

private theorem length_of_mem_kmers {n : ℕ} {s w : List α} (h : w ∈ kmers n s) :
    w.length = n := by
  obtain ⟨i, hi, rfl⟩ := mem_kmers.1 h
  simp only [List.length_take, List.length_drop]; omega

private theorem card_filter_range (p : ℕ → Prop) [DecidablePred p] (m : ℕ) :
    ((Finset.range m).filter p).card = (List.range m).countP (fun i => decide (p i)) := by
  rw [Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
    Multiset.coe_card, List.countP_eq_length_filter]

variable [DecidableEq α]

private theorem count_kmers (q x : List α) :
    (kmers q.length x).count q =
      ((Finset.range (x.length + 1 - q.length)).filter
        fun i => (x.drop i).take q.length = q).card := by
  rw [card_filter_range, kmers, List.count, List.countP_map]
  exact List.countP_congr fun i _ => by simp

end Helpers

variable [DecidableEq α]

/-- **Number of occurrences of a string in a multiset of strings.** For a string `x` and a
multiset `R` of strings, `occ x R` is the multiplicity of `x` in
`KmerEvaluation.kmerMultiset |x| R`, the multiset of the windows `(s.drop i).take |x|` with
`i + |x| ≤ |s|` of the strings `s` of `R` (counted with multiplicity): the number of occurrences
of `x` in the strings of `R`, overlapping occurrences counted separately.

Source: A. Cracco, A. I. Tomescu, "Extremely fast construction and querying of compacted and
colored de Bruijn graphs with GGCAT", Genome Research 33(7) (2023) 1198-1207, Methods,
Preliminaries (`occ(x, R)`). -/
def occ (x : List α) (R : Multiset (List α)) : ℕ :=
  (KmerEvaluation.kmerMultiset x.length R).count x

/-- **Canonical number of occurrences.** For a complement map `c` of the alphabet, a string `x`
and a multiset `R` of strings, `occCn c x R` is `occ x R + occ x⁻¹ R` when the reverse complement
`x⁻¹ = (x.map c).reverse` differs from `x`, and `occ x R` when `x⁻¹ = x`.

Source: A. Cracco, A. I. Tomescu, "Extremely fast construction and querying of compacted and
colored de Bruijn graphs with GGCAT", Genome Research 33(7) (2023) 1198-1207, Methods,
Preliminaries (`occ_cn(x, R)`). -/
def occCn (c : α → α) (x : List α) (R : Multiset (List α)) : ℕ :=
  if x = (x.map c).reverse then occ x R else occ x R + occ (x.map c).reverse R

/-- **Appearance indicator.** For a string `x` and a multiset `R` of strings,
`app x R = min 1 (occ x R)`: `1` when `x` occurs in a string of `R`, and `0` otherwise.

Source: A. Cracco, A. I. Tomescu, "Extremely fast construction and querying of compacted and
colored de Bruijn graphs with GGCAT", Genome Research 33(7) (2023) 1198-1207, Methods,
Preliminaries (`app(x, R)`). -/
def app (x : List α) (R : Multiset (List α)) : ℕ := min 1 (occ x R)

/-- **Canonical appearance indicator.** For a complement map `c`, a string `x` and a multiset `R`
of strings, `appCn c x R = min 1 (occCn c x R)`: `1` when `x` or its reverse complement
`(x.map c).reverse` occurs in a string of `R`, and `0` otherwise.

Source: A. Cracco, A. I. Tomescu, "Extremely fast construction and querying of compacted and
colored de Bruijn graphs with GGCAT", Genome Research 33(7) (2023) 1198-1207, Methods,
Preliminaries (`app_cn(x, R)`). -/
def appCn (c : α → α) (x : List α) (R : Multiset (List α)) : ℕ := min 1 (occCn c x R)

/-- **Prefixes and suffixes of a set of strings.** For a natural number `j` and a finite set `U`
of strings, `ends j U` is the set of the prefixes `x.take j` and the suffixes `x.rtake j` of the
strings `x ∈ U`, of length `j` when `j ≤ |x|`.

Source: A. Cracco, A. I. Tomescu, "Extremely fast construction and querying of compacted and
colored de Bruijn graphs with GGCAT", Genome Research 33(7) (2023) 1198-1207, Methods,
Preliminaries (`ends_k(R)`). -/
def ends (j : ℕ) (U : Finset (List α)) : Finset (List α) :=
  U.image (fun x => x.take j) ∪ U.image (fun x => x.rtake j)

/-- **Occurring only as a prefix or a suffix.** A string `q` occurs in the strings of a finite set
`U` only as a prefix or a suffix when every position `i < |x|` of a string `x ∈ U` at which `q`
occurs, `(x.drop i).take |q| = q`, is `i = 0` or `i + |q| = |x|`.

Source: A. Cracco, A. I. Tomescu, "Extremely fast construction and querying of compacted and
colored de Bruijn graphs with GGCAT", Genome Research 33(7) (2023) 1198-1207, Methods,
Definition 1, Condition 2 (appearing only as prefix or suffix of strings in `U`). -/
def OnlyAtEnds (q : List α) (U : Finset (List α)) : Prop :=
  ∀ x ∈ U, ∀ i < x.length, (x.drop i).take q.length = q → i = 0 ∨ i + q.length = x.length

instance (q : List α) (U : Finset (List α)) : Decidable (OnlyAtEnds q U) := by
  unfold OnlyAtEnds
  infer_instance

-- A statement about all strings of length `n` over a finite alphabet is decided through the
-- finitely many vectors of length `n`.
instance decidableForallLengthEq [Fintype α] (n : ℕ) (P : List α → Prop) [DecidablePred P] :
    Decidable (∀ q : List α, q.length = n → P q) :=
  decidable_of_iff (∀ v : List.Vector α n, P v.toList)
    ⟨fun h q hq => h ⟨q, hq⟩, fun h v => h v.1 v.2⟩

/-- **String-centric maximal unitigs without reverse complements.** For a finite alphabet, natural
numbers `k` and `a`, a multiset `R` of strings and a finite set `U` of strings,
`IsMaximalUnitigSet k a R U` says:

- (0) every `x ∈ U` has `k ≤ |x|`;
- (1) every string `q` of length `k` has `a ≤ occ q R` if and only if `1 ≤ occ q U`;
- (2) every string `q` of length `k - 1` with `1 < occ q U` occurs in the strings of `U` only as a
  prefix or a suffix (`OnlyAtEnds q U`);
- (3) every `q ∈ ends (k - 1) U` has `∑ b, app (q ++ [b]) U ≠ 1` or `∑ b, app (b :: q) U ≠ 1`, the
  sums running over the letters `b` of the alphabet.

This is Definition 1 with `occ` and `app` in place of `occCn` and `appCn` and without its
reverse-complement clause; for `a = 1` it is the source's definition of the maximal unitigs of `R`
without reverse complements.

Source: A. Cracco, A. I. Tomescu, "Extremely fast construction and querying of compacted and
colored de Bruijn graphs with GGCAT", Genome Research 33(7) (2023) 1198-1207, Methods,
Preliminaries (string-centric definition of maximal unitigs) and Definition 1. -/
def IsMaximalUnitigSet [Fintype α] (k a : ℕ) (R : Multiset (List α)) (U : Finset (List α)) :
    Prop :=
  (∀ x ∈ U, k ≤ x.length) ∧
  (∀ q : List α, q.length = k → (a ≤ occ q R ↔ 1 ≤ occ q U.val)) ∧
  (∀ q : List α, q.length = k - 1 → 1 < occ q U.val → OnlyAtEnds q U) ∧
  ∀ q ∈ ends (k - 1) U, (∑ b : α, app (q ++ [b]) U.val) ≠ 1 ∨ (∑ b : α, app (b :: q) U.val) ≠ 1

instance [Fintype α] (k a : ℕ) (R : Multiset (List α)) (U : Finset (List α)) :
    Decidable (IsMaximalUnitigSet k a R U) := by
  unfold IsMaximalUnitigSet
  infer_instance

/-- **Canonical maximal unitigs.** For a finite alphabet with a complement map `c`, a `k`-mer size
`k`, an abundance threshold `a`, a multiset `R` of strings and a finite set `U` of strings,
`IsCanonicalMaximalUnitigSet c k a R U` says, writing `x⁻¹ = (x.map c).reverse`:

- (0) every `x ∈ U` has `k ≤ |x|`, and `x ≠ y⁻¹` for all `x, y ∈ U`;
- (1) every string `q` of length `k` has `a ≤ occCn c q R` if and only if `1 ≤ occCn c q U`;
- (2) every string `q` of length `k - 1` with `1 < occCn c q U` has `q` and `q⁻¹` occurring in the
  strings of `U` only as a prefix or a suffix (`OnlyAtEnds`);
- (3) every `q ∈ ends (k - 1) U` has `∑ b, appCn c (q ++ [b]) U ≠ 1` or
  `∑ b, appCn c (b :: q) U ≠ 1`, the sums running over the letters `b` of the alphabet.

The source states it for `k ≥ 2`, `a ≥ 1` and DNA strings with the Watson–Crick complement.

Source: A. Cracco, A. I. Tomescu, "Extremely fast construction and querying of compacted and
colored de Bruijn graphs with GGCAT", Genome Research 33(7) (2023) 1198-1207, Methods,
Definition 1. -/
def IsCanonicalMaximalUnitigSet [Fintype α] (c : α → α) (k a : ℕ) (R : Multiset (List α))
    (U : Finset (List α)) : Prop :=
  (∀ x ∈ U, k ≤ x.length) ∧ (∀ x ∈ U, ∀ y ∈ U, x ≠ (y.map c).reverse) ∧
  (∀ q : List α, q.length = k → (a ≤ occCn c q R ↔ 1 ≤ occCn c q U.val)) ∧
  (∀ q : List α, q.length = k - 1 → 1 < occCn c q U.val →
    OnlyAtEnds q U ∧ OnlyAtEnds (q.map c).reverse U) ∧
  ∀ q ∈ ends (k - 1) U,
    (∑ b : α, appCn c (q ++ [b]) U.val) ≠ 1 ∨ (∑ b : α, appCn c (b :: q) U.val) ≠ 1

instance [Fintype α] (c : α → α) (k a : ℕ) (R : Multiset (List α)) (U : Finset (List α)) :
    Decidable (IsCanonicalMaximalUnitigSet c k a R U) := by
  unfold IsCanonicalMaximalUnitigSet
  infer_instance

/-- **Solid `k`-mers of a multiset of strings.** For natural numbers `k` and `a` and a multiset
`R` of strings, `solidKmers k a R` is the finite set of the `k`-mers `q` of the strings of `R` (the
elements of `KmerEvaluation.kmerMultiset k R`) with `a ≤ occ q R`; for `a = 1` it is the set of all
`k`-mers of `R`, the edges of its de Bruijn graph.

Source: A. Cracco, A. I. Tomescu, "Extremely fast construction and querying of compacted and
colored de Bruijn graphs with GGCAT", Genome Research 33(7) (2023) 1198-1207, Methods,
Preliminaries (the edges of the de Bruijn graph are the `k`-mers of `R`) and Definition 1
(abundance threshold). -/
def solidKmers (k a : ℕ) (R : Multiset (List α)) : Finset (List α) :=
  (KmerEvaluation.kmerMultiset k R).toFinset.filter fun q => a ≤ occ q R

section Occurrences

private theorem occ_eq_sum (x : List α) (R : Multiset (List α)) :
    occ x R = (R.map fun s => (kmers x.length s).count x).sum := by
  simp only [occ, KmerEvaluation.kmerMultiset, Multiset.count_bind, Multiset.coe_count]
  congr 1
  refine Multiset.map_congr rfl fun s _ => ?_
  simp only [List.count, List.countP_eq_length_filter]
  congr 2
  funext w
  simp

private def occSet (q : List α) (U : Finset (List α)) : Finset ((_ : List α) × ℕ) :=
  U.sigma fun x => (Finset.range (x.length + 1 - q.length)).filter
    fun i => (x.drop i).take q.length = q

private theorem mem_occSet {q x : List α} {U : Finset (List α)} {i : ℕ} :
    (⟨x, i⟩ : (_ : List α) × ℕ) ∈ occSet q U ↔
      x ∈ U ∧ i + q.length ≤ x.length ∧ (x.drop i).take q.length = q := by
  simp only [occSet, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩

private theorem occ_val (q : List α) (U : Finset (List α)) :
    occ q U.val = (occSet q U).card := by
  rw [occ_eq_sum, ← Finset.sum_eq_multiset_sum, occSet, Finset.card_sigma]
  exact Finset.sum_congr rfl fun x _ => count_kmers q x

private theorem two_le_occ {q x y : List α} {U : Finset (List α)} {i j : ℕ}
    (hx : x ∈ U) (hi : i + q.length ≤ x.length) (hxi : (x.drop i).take q.length = q)
    (hy : y ∈ U) (hj : j + q.length ≤ y.length) (hyj : (y.drop j).take q.length = q)
    (hne : x ≠ y ∨ i ≠ j) : 2 ≤ occ q U.val := by
  rw [occ_val]
  refine Finset.one_lt_card.2 ⟨⟨x, i⟩, mem_occSet.2 ⟨hx, hi, hxi⟩, ⟨y, j⟩,
    mem_occSet.2 ⟨hy, hj, hyj⟩, fun h => ?_⟩
  injection h with h1 h2
  rcases hne with hne | hne
  · exact hne h1
  · exact hne h2

private theorem occ_le_one {q : List α} {U : Finset (List α)}
    (h : ∀ x ∈ U, ∀ y ∈ U, ∀ i j, i + q.length ≤ x.length → (x.drop i).take q.length = q →
      j + q.length ≤ y.length → (y.drop j).take q.length = q → x = y ∧ i = j) :
    occ q U.val ≤ 1 := by
  rw [occ_val]
  refine Finset.card_le_one.2 fun ⟨x, i⟩ ha ⟨y, j⟩ hb => ?_
  obtain ⟨hx, hi, hxi⟩ := mem_occSet.1 ha
  obtain ⟨hy, hj, hyj⟩ := mem_occSet.1 hb
  obtain ⟨rfl, rfl⟩ := h x hx y hy i j hi hxi hj hyj
  rfl

private theorem one_le_occ_iff {q : List α} {U : Finset (List α)} :
    1 ≤ occ q U.val ↔ ∃ x ∈ U, q ∈ kmers q.length x := by
  rw [occ_val, Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, ← Ne,
    ← Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨⟨x, i⟩, h⟩
    obtain ⟨hx, hi, hxi⟩ := mem_occSet.1 h
    exact ⟨x, hx, mem_kmers.2 ⟨i, hi, hxi⟩⟩
  · rintro ⟨x, hx, h⟩
    obtain ⟨i, hi, hxi⟩ := mem_kmers.1 h
    exact ⟨⟨x, i⟩, mem_occSet.2 ⟨hx, hi, hxi⟩⟩

private theorem occ_pos_iff {q : List α} {R : Multiset (List α)} :
    0 < occ q R ↔ ∃ s ∈ R, q ∈ kmers q.length s := by
  induction R using Multiset.induction_on with
  | empty => simp [occ_eq_sum]
  | cons s R ih =>
    simp only [occ_eq_sum, Multiset.map_cons, Multiset.sum_cons, Multiset.mem_cons] at ih ⊢
    rw [Nat.add_pos_iff_pos_or_pos, ih, List.count_pos_iff]
    constructor
    · rintro (h | ⟨t, ht, h⟩)
      · exact ⟨s, Or.inl rfl, h⟩
      · exact ⟨t, Or.inr ht, h⟩
    · rintro ⟨t, rfl | ht, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, ht, h⟩

private theorem mem_solidKmers {k a : ℕ} (ha : 1 ≤ a) {R : Multiset (List α)} {q : List α} :
    q ∈ solidKmers k a R ↔ q.length = k ∧ a ≤ occ q R := by
  simp only [solidKmers, Finset.mem_filter, Multiset.mem_toFinset, KmerEvaluation.kmerMultiset,
    Multiset.mem_bind, Multiset.mem_coe]
  constructor
  · rintro ⟨⟨s, -, hs⟩, h⟩
    exact ⟨length_of_mem_kmers hs, h⟩
  · rintro ⟨hl, h⟩
    obtain ⟨s, hs, hq⟩ := occ_pos_iff.1 (by omega : 0 < occ q R)
    exact ⟨⟨s, hs, by rw [← hl]; exact hq⟩, h⟩

end Occurrences

section Degrees

private theorem outDeg_eq {K : Finset (List α)} {u : List α} (hu : u ∈ K) :
    outDeg K u = (K.filter fun w => w.dropLast = u.tail).card := by
  unfold outDeg
  congr 1
  apply Finset.filter_congr
  intro w hw
  simp only [deBruijnAdj, kmerEdge, hu, hw, true_and]
  exact eq_comm

private theorem inDeg_eq {K : Finset (List α)} {v : List α} (hv : v ∈ K) :
    inDeg K v = (K.filter fun w => w.tail = v.dropLast).card := by
  unfold inDeg
  congr 1
  apply Finset.filter_congr
  intro w hw
  simp only [deBruijnAdj, kmerEdge, hv, hw, true_and]

private theorem app_eq_ite {K : Finset (List α)} {V : Multiset (List α)} {w : List α}
    (h : 1 ≤ occ w V ↔ w ∈ K) : app w V = if w ∈ K then 1 else 0 := by
  unfold app
  split_ifs with hw
  · have := h.2 hw; omega
  · have := mt h.1 hw; omega

private theorem sum_app_append [Fintype α] {K : Finset (List α)} {V : Multiset (List α)}
    {q : List α} (hK : ∀ w ∈ K, w ≠ []) (h : ∀ b : α, 1 ≤ occ (q ++ [b]) V ↔ q ++ [b] ∈ K) :
    ∑ b : α, app (q ++ [b]) V = (K.filter fun w => w.dropLast = q).card := by
  simp only [fun b => app_eq_ite (h b)]
  rw [Finset.sum_boole, Nat.cast_id]
  apply Finset.card_bij (fun b _ => q ++ [b])
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact ⟨hb, List.dropLast_concat⟩
  · intro b₁ _ b₂ _ h
    simpa using h
  · intro w hw
    simp only [Finset.mem_filter] at hw
    obtain ⟨hwK, hwq⟩ := hw
    refine ⟨w.getLast (hK w hwK), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hwq, List.dropLast_append_getLast (hK w hwK)]
      exact hwK
    · rw [← hwq, List.dropLast_append_getLast (hK w hwK)]

private theorem sum_app_cons [Fintype α] {K : Finset (List α)} {V : Multiset (List α)}
    {q : List α} (hK : ∀ w ∈ K, w ≠ []) (h : ∀ b : α, 1 ≤ occ (b :: q) V ↔ b :: q ∈ K) :
    ∑ b : α, app (b :: q) V = (K.filter fun w => w.tail = q).card := by
  simp only [fun b => app_eq_ite (h b)]
  rw [Finset.sum_boole, Nat.cast_id]
  apply Finset.card_bij (fun b _ => b :: q)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact ⟨hb, rfl⟩
  · intro b₁ _ b₂ _ h
    simpa using h
  · intro w hw
    simp only [Finset.mem_filter] at hw
    obtain ⟨hwK, hwq⟩ := hw
    refine ⟨w.head (hK w hwK), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hwq, List.cons_head_tail]
      exact hwK
    · rw [← hwq, List.cons_head_tail]

end Degrees

section Windows

omit [DecidableEq α] in
private theorem window_dropLast (x : List α) (n i : ℕ) (h : i + (n + 1) ≤ x.length) :
    ((x.drop i).take (n + 1)).dropLast = (x.drop i).take n := by
  rw [List.dropLast_take (by simp only [List.length_drop]; omega)]
  rfl

omit [DecidableEq α] in
private theorem window_tail (x : List α) (n i : ℕ) :
    ((x.drop i).take (n + 1)).tail = (x.drop (i + 1)).take n := by
  rw [List.tail_take_eq_take_tail, List.tail_drop]
  rfl

end Windows

section Main

variable [Fintype α] {n a : ℕ} {R : Multiset (List α)} {U : Finset (List α)}

private theorem cond1_iff (ha : 1 ≤ a) (hU : IsMaximalUnitigSet (n + 1) a R U) {w : List α}
    (hw : w.length = n + 1) : 1 ≤ occ w U.val ↔ w ∈ solidKmers (n + 1) a R := by
  rw [mem_solidKmers ha, ← hU.2.1 w hw]
  exact ⟨fun h => ⟨hw, h⟩, fun h => h.2⟩

private theorem length_of_mem_ends (hU : IsMaximalUnitigSet (n + 1) a R U) {q : List α}
    (hq : q ∈ ends n U) : q.length = n := by
  simp only [ends, Finset.mem_union, Finset.mem_image] at hq
  rcases hq with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · have := hU.1 x hx; simp only [List.length_take]; omega
  · have := hU.1 x hx; simp only [List.rtake, List.length_drop]; omega

private theorem ends_degrees (ha : 1 ≤ a) (hU : IsMaximalUnitigSet (n + 1) a R U) {q : List α}
    (hq : q ∈ ends n U) :
    ((solidKmers (n + 1) a R).filter fun w => w.dropLast = q).card ≠ 1 ∨
      ((solidKmers (n + 1) a R).filter fun w => w.tail = q).card ≠ 1 := by
  have hql := length_of_mem_ends hU hq
  have hK : ∀ w ∈ solidKmers (n + 1) a R, w ≠ [] := fun w hw h => by
    have := ((mem_solidKmers ha).1 hw).1; simp [h] at this
  have h3 := hU.2.2.2 q (by simpa using hq)
  rwa [sum_app_append hK fun b => cond1_iff ha hU (by simp [hql]),
    sum_app_cons hK fun b => cond1_iff ha hU (by simp [hql])] at h3

private theorem internal_unique (hU : IsMaximalUnitigSet (n + 1) a R U) {x : List α} (hx : x ∈ U)
    {i : ℕ} (hi0 : 0 < i) (hin : i + n < x.length) {y : List α} (hy : y ∈ U) {j : ℕ}
    (hj : j + n ≤ y.length) (hyj : (y.drop j).take n = (x.drop i).take n) : y = x ∧ j = i := by
  have hql : ((x.drop i).take n).length = n := by
    simp only [List.length_take, List.length_drop]; omega
  have hle : occ ((x.drop i).take n) U.val ≤ 1 := by
    by_contra hc
    rcases hU.2.2.1 ((x.drop i).take n) (by omega) (by omega) x hx i (by omega) (by rw [hql])
      with h | h <;> omega
  by_contra hne
  have := two_le_occ (x := y) (y := x) (i := j) (j := i) hy (by rw [hql]; exact hj)
    (by rw [hql]; exact hyj) hx (by rw [hql]; omega) (by rw [hql])
    (by by_contra h; push Not at h; exact hne ⟨h.1, h.2⟩)
  omega

private theorem isUnitig_kmers (ha : 1 ≤ a) (hU : IsMaximalUnitigSet (n + 1) a R U) {x : List α}
    (hx : x ∈ U) : IsUnitig (solidKmers (n + 1) a R) (kmers (n + 1) x) := by
  set K := solidKmers (n + 1) a R with hKdef
  have hxl : n + 1 ≤ x.length := hU.1 x hx
  have hlen : (kmers (n + 1) x).length = x.length - n := by rw [length_kmers]; omega
  have hmem : ∀ w ∈ kmers (n + 1) x, w ∈ K := by
    intro w hw
    have hwl := length_of_mem_kmers hw
    exact (cond1_iff ha hU hwl).1 (one_le_occ_iff.2 ⟨x, hx, by rw [hwl]; exact hw⟩)
  have hwin : ∀ i, i + (n + 1) ≤ x.length → (x.drop i).take (n + 1) ∈ K := fun i hi =>
    hmem _ (mem_kmers.2 ⟨i, hi, rfl⟩)
  have hoccK : ∀ w ∈ K, ∃ y ∈ U, ∃ j, j + (n + 1) ≤ y.length ∧ (y.drop j).take (n + 1) = w := by
    intro w hw
    have hwl := ((mem_solidKmers ha).1 hw).1
    obtain ⟨y, hy, hwy⟩ := one_le_occ_iff.1 ((cond1_iff ha hU hwl).2 hw)
    rw [hwl] at hwy
    obtain ⟨j, hj, hyj⟩ := mem_kmers.1 hwy
    exact ⟨y, hy, j, hj, hyj⟩
  have hforced : ∀ i, i + 1 < (kmers (n + 1) x).length →
      Forced K ((x.drop i).take (n + 1)) ((x.drop (i + 1)).take (n + 1)) := by
    intro i hi
    rw [hlen] at hi
    have hu := hwin i (by omega)
    have hv := hwin (i + 1) (by omega)
    have hut : ((x.drop i).take (n + 1)).tail = (x.drop (i + 1)).take n := window_tail x n i
    have hvd : ((x.drop (i + 1)).take (n + 1)).dropLast = (x.drop (i + 1)).take n :=
      window_dropLast x n (i + 1) (by omega)
    refine ⟨⟨hu, hv, by simp only [kmerEdge, hut, hvd]⟩, ?_, ?_⟩
    · rw [outDeg_eq hu, Finset.card_eq_one]
      refine ⟨(x.drop (i + 1)).take (n + 1), ?_⟩
      ext w
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hwd⟩
        obtain ⟨y, hy, j, hj, rfl⟩ := hoccK w hw
        rw [window_dropLast y n j hj, hut] at hwd
        obtain ⟨rfl, rfl⟩ := internal_unique hU hx (i := i + 1) (by omega) (by omega) hy
          (by omega) hwd
        rfl
      · rintro rfl
        exact ⟨hv, by rw [hvd, hut]⟩
    · rw [inDeg_eq hv, Finset.card_eq_one]
      refine ⟨(x.drop i).take (n + 1), ?_⟩
      ext w
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hwt⟩
        obtain ⟨y, hy, j, hj, rfl⟩ := hoccK w hw
        rw [window_tail y n j, hvd] at hwt
        obtain ⟨rfl, hji⟩ := internal_unique hU hx (i := i + 1) (by omega) (by omega) hy
          (by omega) hwt
        rw [show j = i by omega]
      · rintro rfl
        exact ⟨hu, by rw [hvd, hut]⟩
  have hd0 : (x.take (n + 1)).dropLast = x.take n := by
    simpa using window_dropLast x n 0 (by omega)
  refine ⟨⟨?_, hmem, ?_, ?_⟩, fun u hu => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← List.length_pos_iff]
    omega
  · rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij heq
    rw [getElem_kmers, getElem_kmers] at heq
    rw [hlen] at hi hj
    have h2 := congrArg List.dropLast heq
    rw [window_dropLast x n i (by omega), window_dropLast x n j (by omega)] at h2
    have := internal_unique hU hx (i := j) (by omega) (by omega) hx (j := i) (by omega) h2
    omega
  · rw [List.isChain_iff_getElem]
    intro i hi
    rw [getElem_kmers, getElem_kmers]
    exact hforced i hi
  · have hf := h.forced 0 (by simp only [List.length_cons]; omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hf
    rw [getElem_kmers] at hf
    simp only [List.drop_zero] at hf
    have hadj : u.tail = (x.take (n + 1)).dropLast := hf.1.2.2
    have h1 := hf.2.1
    have h2 := hf.2.2
    rw [outDeg_eq hu, hadj, hd0] at h1
    rw [inDeg_eq hf.1.2.1, hd0] at h2
    have hq : x.take n ∈ ends n U := by
      simp only [ends, Finset.mem_union, Finset.mem_image]
      exact Or.inl ⟨x, hx, rfl⟩
    rcases ends_degrees ha hU hq with h | h <;> contradiction
  · have hlast := (List.isChain_append.1 h.2.2.2).2.2
      ((kmers (n + 1) x)[(kmers (n + 1) x).length - 1]'(by omega))
      (by simp [List.getLast?_eq_getElem?]) u (by simp)
    rw [getElem_kmers] at hlast
    have hlt : ((x.drop ((kmers (n + 1) x).length - 1)).take (n + 1)).tail = x.rtake n := by
      rw [window_tail, hlen, List.rtake, show x.length - n - 1 + 1 = x.length - n by omega]
      exact List.take_of_length_le (by simp only [List.length_drop]; omega)
    have hadj : x.rtake n = u.dropLast := by rw [← hlt]; exact hlast.1.2.2
    have h1 := hlast.2.1
    have h2 := hlast.2.2
    rw [outDeg_eq hlast.1.1, hlt] at h1
    rw [inDeg_eq hu, ← hadj] at h2
    have hq : x.rtake n ∈ ends n U := by
      simp only [ends, Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨x, hx, rfl⟩
    rcases ends_degrees ha hU hq with h | h <;> contradiction

omit [Fintype α] in
private theorem eq_of_getElem_eq {K : Finset (List α)} {p p' : List (List α)} (hp : IsUnitig K p)
    (hp' : IsUnitig K p') (hc : ¬IsCircular K p) (hc' : ¬IsCircular K p') {i j : ℕ}
    (hi : i < p.length) (hj : j < p'.length) (h : p[i] = p'[j]) : p = p' ∧ i = j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd (hp.isCircular_of_lt hp' hi hj h hij) hc
  · refine ⟨hp.eq_of_head hp' (by omega) (by omega) ?_, rfl⟩
    simpa using hp.1.getElem_sub hp'.1 hi hj h i le_rfl le_rfl
  · exact absurd (hp'.isCircular_of_lt hp hj hi h.symm hij) hc'

omit [Fintype α] in
private theorem kmers_spell_unitig {K : Finset (List α)} (hK : ∀ w ∈ K, w.length = n + 1)
    {p : List (List α)} (hp : IsUnitig K p) :
    kmers (n + 1) (spell p) = p ∧ (spell p).length = n + 1 + p.length - 1 :=
  kmers_spell_of_isChain (n + 1) (by omega) p hp.1.1 (fun w hw => hK w (hp.1.mem hw))
    (hp.1.2.2.2.imp fun _ _ h => h.1.2.2)

private theorem forward (ha : 1 ≤ a) (hU : IsMaximalUnitigSet (n + 1) a R U) :
    (∀ p, IsUnitig (solidKmers (n + 1) a R) p → ¬IsCircular (solidKmers (n + 1) a R) p) ∧
      U = (unitigs (solidKmers (n + 1) a R)).image spell := by
  set K := solidKmers (n + 1) a R with hKdef
  have hunit : ∀ x ∈ U, IsUnitig K (kmers (n + 1) x) := fun x hx => isUnitig_kmers ha hU hx
  have hspell : ∀ x ∈ U, spell (kmers (n + 1) x) = x := fun x hx => by
    simpa using spell_kmers (n + 2) (by omega) x (by have := hU.1 x hx; omega)
  have hocc : ∀ v ∈ K, ∃ x ∈ U, v ∈ kmers (n + 1) x := by
    intro v hv
    have hvl := ((mem_solidKmers ha).1 hv).1
    obtain ⟨x, hx, h⟩ := one_le_occ_iff.1 ((cond1_iff ha hU hvl).2 hv)
    exact ⟨x, hx, by rw [← hvl]; exact h⟩
  have hncx : ∀ x ∈ U, ¬IsCircular K (kmers (n + 1) x) := by
    intro x hx hc
    have hxl : n + 1 ≤ x.length := hU.1 x hx
    have hlen : (kmers (n + 1) x).length = x.length - n := by rw [length_kmers]; omega
    have hf := (isCircular_iff (by omega)).1 hc
    have hadj : (kmers (n + 1) x)[(kmers (n + 1) x).length - 1].tail =
        (kmers (n + 1) x)[0].dropLast := hf.1.2.2
    have h1 := hf.2.1
    have h2 := hf.2.2
    have hd0 : (kmers (n + 1) x)[0].dropLast = x.take n := by
      rw [getElem_kmers]; simpa using window_dropLast x n 0 (by omega)
    rw [outDeg_eq hf.1.1, hadj, hd0] at h1
    rw [inDeg_eq hf.1.2.1, hd0] at h2
    have hq : x.take n ∈ ends n U := by
      simp only [ends, Finset.mem_union, Finset.mem_image]
      exact Or.inl ⟨x, hx, rfl⟩
    rcases ends_degrees ha hU hq with h | h <;> contradiction
  have hnc : ∀ p, IsUnitig K p → ¬IsCircular K p := by
    intro p hp hc
    have hp0 : 0 < p.length := List.length_pos_iff.2 hp.1.1
    obtain ⟨x, hx, hpx⟩ := hocc p[0] (hp.1.mem (List.getElem_mem _))
    obtain ⟨m, hm⟩ := hp.eq_rotate hc (hunit x hx) (List.getElem_mem hp0) hpx
    exact hncx x hx (hm ▸ (hp.1.rotate hc m).2)
  refine ⟨hnc, ?_⟩
  ext x
  simp only [Finset.mem_image, mem_unitigs]
  constructor
  · intro hx
    exact ⟨_, hunit x hx, hspell x hx⟩
  · rintro ⟨p, hp, rfl⟩
    have hp0 : 0 < p.length := List.length_pos_iff.2 hp.1.1
    obtain ⟨y, hy, hpy⟩ := hocc p[0] (hp.1.mem (List.getElem_mem _))
    obtain ⟨j, hj, hyj⟩ := List.getElem_of_mem hpy
    obtain ⟨rfl, -⟩ := eq_of_getElem_eq hp (hunit y hy) (hnc p hp) (hnc _ (hunit y hy)) hp0 hj
      hyj.symm
    rw [hspell y hy]
    exact hy

private theorem backward (ha : 1 ≤ a)
    (hnc : ∀ p, IsUnitig (solidKmers (n + 1) a R) p → ¬IsCircular (solidKmers (n + 1) a R) p) :
    IsMaximalUnitigSet (n + 1) a R ((unitigs (solidKmers (n + 1) a R)).image spell) := by
  set K := solidKmers (n + 1) a R with hKdef
  have hKl : ∀ w ∈ K, w.length = n + 1 := fun w hw => ((mem_solidKmers ha).1 hw).1
  have hK : ∀ w ∈ K, w ≠ [] := fun w hw h => by have := hKl w hw; simp [h] at this
  have hmemU : ∀ {x}, x ∈ (unitigs K).image spell ↔ ∃ p, IsUnitig K p ∧ spell p = x := by
    intro x
    simp [mem_unitigs]
  have hget : ∀ {p : List (List α)}, IsUnitig K p → ∀ j (hj : j < p.length),
      p[j] = ((spell p).drop j).take (n + 1) := by
    intro p hp j hj
    have hpk := (kmers_spell_unitig hKl hp).1
    exact (List.getElem_of_eq hpk.symm hj).trans (getElem_kmers _ _ _ _)
  have hlen : ∀ {p : List (List α)}, IsUnitig K p → (spell p).length = n + p.length := by
    intro p hp
    have := (kmers_spell_unitig hKl hp).2
    have := List.length_pos_iff.2 hp.1.1
    omega
  have h0 : ∀ x ∈ (unitigs K).image spell, n + 1 ≤ x.length := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := hmemU.1 hx
    have := hlen hp
    have := List.length_pos_iff.2 hp.1.1
    omega
  have h1 : ∀ q : List α, q.length = n + 1 →
      (a ≤ occ q R ↔ 1 ≤ occ q ((unitigs K).image spell).val) := by
    intro q hq
    rw [one_le_occ_iff, hq]
    constructor
    · intro h
      obtain ⟨p, hp, hqp⟩ := exists_unitig_mem ((mem_solidKmers ha).2 ⟨hq, h⟩)
      exact ⟨spell p, hmemU.2 ⟨p, hp, rfl⟩, by rw [(kmers_spell_unitig hKl hp).1]; exact hqp⟩
    · rintro ⟨x, hx, hqx⟩
      obtain ⟨p, hp, rfl⟩ := hmemU.1 hx
      rw [(kmers_spell_unitig hKl hp).1] at hqx
      exact ((mem_solidKmers ha).1 (hp.1.mem hqx)).2
  have h1' : ∀ w : List α, w.length = n + 1 →
      (1 ≤ occ w ((unitigs K).image spell).val ↔ w ∈ K) := by
    intro w hw
    rw [← h1 w hw, mem_solidKmers ha]
    exact ⟨fun h => ⟨hw, h⟩, fun h => h.2⟩
  refine ⟨h0, h1, ?_, ?_⟩
  · intro q hq _ x hx i hi hxi
    replace hq : q.length = n := by omega
    rw [hq] at hxi
    by_contra hcon
    push Not at hcon
    obtain ⟨hi0, hin⟩ := hcon
    rw [hq] at hin
    obtain ⟨p, hp, rfl⟩ := hmemU.1 hx
    have hsl := hlen hp
    have hin' : i + n ≤ (spell p).length := by
      have := congrArg List.length hxi
      simp only [List.length_take, List.length_drop] at this
      omega
    have hpi : i < p.length := by omega
    have hp1 : i - 1 < p.length := by omega
    have ht : p[i - 1].tail = q := by
      rw [hget hp (i - 1) hp1, window_tail, show i - 1 + 1 = i by omega, hxi]
    have hd : p[i].dropLast = q := by
      rw [hget hp i hpi, window_dropLast _ n i (by omega), hxi]
    have hf : Forced K p[i - 1] p[i] := by
      have := hp.1.forced (i - 1) (by omega)
      simp only [show i - 1 + 1 = i by omega] at this
      exact this
    have hall : ∀ y ∈ (unitigs K).image spell, ∀ j, j + q.length ≤ y.length →
        (y.drop j).take q.length = q → y = spell p ∧ j = i := by
      intro y hy j hj hyj
      rw [hq] at hj hyj
      obtain ⟨p', hp', rfl⟩ := hmemU.1 hy
      have hsl' := hlen hp'
      rcases Nat.lt_or_ge j p'.length with hjp | hjp
      · have hd' : p'[j].dropLast = q := by
          rw [hget hp' j hjp, window_dropLast _ n j (by omega), hyj]
        have hadj : deBruijnAdj K p[i - 1] p'[j] :=
          ⟨hp.1.mem (List.getElem_mem _), hp'.1.mem (List.getElem_mem _), by
            simp only [kmerEdge]; rw [ht, hd']⟩
        have := eq_of_forced_of_adj hf hadj
        obtain ⟨rfl, rfl⟩ := eq_of_getElem_eq hp hp' (hnc p hp) (hnc p' hp') hpi hjp this.symm
        exact ⟨rfl, rfl⟩
      · have hp'0 := List.length_pos_iff.2 hp'.1.1
        have hj1 : j - 1 < p'.length := by omega
        have ht' : p'[j - 1].tail = q := by
          rw [hget hp' (j - 1) hj1, window_tail, show j - 1 + 1 = j by omega, hyj]
        have hadj : deBruijnAdj K p'[j - 1] p[i] :=
          ⟨hp'.1.mem (List.getElem_mem _), hp.1.mem (List.getElem_mem _), by
            simp only [kmerEdge]; rw [ht', hd]⟩
        have := eq_of_forced_of_adj' hf hadj
        obtain ⟨rfl, h⟩ := eq_of_getElem_eq hp hp' (hnc p hp) (hnc p' hp') hp1 hj1 this.symm
        exact ⟨rfl, by omega⟩
    have hle := occ_le_one (q := q) (U := (unitigs K).image spell)
      fun y hy z hz j l hj hyj hl hzl => by
      obtain ⟨rfl, rfl⟩ := hall y hy j hj hyj
      obtain ⟨rfl, rfl⟩ := hall z hz l hl hzl
      exact ⟨rfl, rfl⟩
    omega
  · intro q hq
    replace hq : q ∈ ends n ((unitigs K).image spell) := by simpa using hq
    have hql : q.length = n := by
      simp only [ends, Finset.mem_union, Finset.mem_image] at hq
      rcases hq with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · have := h0 x (Finset.mem_image.2 hx); simp only [List.length_take]; omega
      · have := h0 x (Finset.mem_image.2 hx); simp only [List.rtake, List.length_drop]; omega
    rw [sum_app_append hK fun b => h1' _ (by simp [hql]),
      sum_app_cons hK fun b => h1' _ (by simp [hql])]
    by_contra hcon
    push Not at hcon
    obtain ⟨hout, hin⟩ := hcon
    simp only [ends, Finset.mem_union, Finset.mem_image] at hq
    rcases hq with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := hmemU.1 (Finset.mem_image.2 hx)
      have hsl := hlen hp
      have hp0 := List.length_pos_iff.2 hp.1.1
      have hd0 : p[0].dropLast = (spell p).take n := by
        rw [hget hp 0 hp0]; simpa using window_dropLast (spell p) n 0 (by omega)
      have hp0K : p[0] ∈ K := hp.1.mem (List.getElem_mem _)
      obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hin
      have hu' : u ∈ K.filter fun w => w.tail = (spell p).take n := hu ▸ Finset.mem_singleton_self u
      rw [Finset.mem_filter] at hu'
      obtain ⟨huK, hut⟩ := hu'
      have hfu : Forced K u p[0] :=
        ⟨⟨huK, hp0K, by simp only [kmerEdge]; rw [hut, hd0]⟩,
          by rw [outDeg_eq huK, hut]; exact hout, by rw [inDeg_eq hp0K, hd0]; exact hin⟩
      by_cases hup : u ∈ p
      · obtain ⟨m, hm, hum⟩ := List.getElem_of_mem hup
        rcases Nat.lt_or_ge (m + 1) p.length with hm1 | hm1
        · have hfm := hp.1.forced m hm1
          rw [hum] at hfm
          have := eq_of_forced_of_adj hfm hfu.1
          have := (hp.1.2.2.1.getElem_inj_iff).1 this
          omega
        · apply hnc p hp
          rw [isCircular_iff hp0]
          have e : p[p.length - 1] = u := by
            rw [← hum]; congr 1; omega
          rw [e]
          exact hfu
      · apply (hp.2 u huK).1
        obtain ⟨v, vs, rfl⟩ := List.exists_cons_of_ne_nil hp.1.1
        refine ⟨List.cons_ne_nil _ _, ?_, List.nodup_cons.2 ⟨hup, hp.1.2.2.1⟩,
          List.isChain_cons_cons.2 ⟨hfu, hp.1.2.2.2⟩⟩
        intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact huK
        · exact hp.1.mem hw
    · obtain ⟨p, hp, rfl⟩ := hmemU.1 (Finset.mem_image.2 hx)
      have hsl := hlen hp
      have hp0 := List.length_pos_iff.2 hp.1.1
      have hl1 : p.length - 1 < p.length := by omega
      have htl : p[p.length - 1].tail = (spell p).rtake n := by
        rw [hget hp _ hl1, window_tail, show p.length - 1 + 1 = p.length by omega, List.rtake,
          show (spell p).length - n = p.length by omega]
        exact List.take_of_length_le (by simp only [List.length_drop]; omega)
      have hlK : p[p.length - 1] ∈ K := hp.1.mem (List.getElem_mem _)
      obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hout
      have hv' : v ∈ K.filter fun w => w.dropLast = (spell p).rtake n :=
        hv ▸ Finset.mem_singleton_self v
      rw [Finset.mem_filter] at hv'
      obtain ⟨hvK, hvd⟩ := hv'
      have hfv : Forced K p[p.length - 1] v :=
        ⟨⟨hlK, hvK, by simp only [kmerEdge]; rw [htl, hvd]⟩,
          by rw [outDeg_eq hlK, htl]; exact hout, by rw [inDeg_eq hvK, hvd]; exact hin⟩
      by_cases hvp : v ∈ p
      · obtain ⟨m, hm, hvm⟩ := List.getElem_of_mem hvp
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · apply hnc p hp
          rw [isCircular_iff hp0, hvm]
          exact hfv
        · have hfm := hp.1.forced (m - 1) (by omega)
          simp only [show m - 1 + 1 = m by omega] at hfm
          rw [hvm] at hfm
          have := eq_of_forced_of_adj' hfm hfv.1
          have := (hp.1.2.2.1.getElem_inj_iff).1 this
          omega
      · apply (hp.2 v hvK).2
        refine ⟨by simp, ?_, ?_, ?_⟩
        · intro w hw
          rcases List.mem_append.1 hw with hw | hw
          · exact hp.1.mem hw
          · rw [List.mem_singleton.1 hw]; exact hvK
        · exact List.nodup_append.2 ⟨hp.1.2.2.1, List.nodup_singleton v, by
            intro b hb; simp only [List.mem_singleton, ne_eq, forall_eq]; rintro rfl; exact hvp hb⟩
        · refine List.isChain_append.2 ⟨hp.1.2.2.2, List.isChain_singleton v, ?_⟩
          intro x hx y hy
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hl1, Option.mem_def,
            Option.some_inj] at hx
          rw [List.head?_cons, Option.mem_def, Option.some_inj] at hy
          rw [← hx, ← hy]
          exact hfv

end Main

/-- **Forced steps are internal nodes of in- and out-degree one.** For a finite set `K` of words
and words `u`, `v`, the step `u → v` is forced in the node-centric de Bruijn graph of `K`
(`CompactedDeBruijn.Forced`) exactly when `u` and `v` lie in `K`, `u.tail = v.dropLast`, and, in
the edge-centric de Bruijn graph of `K` (one edge from `w.dropLast` to `w.tail` for each `w ∈ K`),
the node `u.tail` is the start of exactly one edge and the end of exactly one edge.

Source: A. Cracco, A. I. Tomescu, "Extremely fast construction and querying of compacted and
colored de Bruijn graphs with GGCAT", Genome Research 33(7) (2023) 1198-1207, Methods,
Preliminaries (a unitig is a path whose internal nodes have in- and out-degree one). -/
theorem forced_iff {K : Finset (List α)} {u v : List α} :
    Forced K u v ↔ u ∈ K ∧ v ∈ K ∧ u.tail = v.dropLast ∧
      (K.filter fun w => w.dropLast = u.tail).card = 1 ∧
      (K.filter fun w => w.tail = u.tail).card = 1 := by
  constructor
  · rintro ⟨⟨hu, hv, he⟩, ho, hi⟩
    have he' : u.tail = v.dropLast := he
    refine ⟨hu, hv, he', ?_, ?_⟩
    · rwa [outDeg_eq hu] at ho
    · rwa [inDeg_eq hv, ← he'] at hi
  · rintro ⟨hu, hv, he, ho, hi⟩
    refine ⟨⟨hu, hv, he⟩, ?_, ?_⟩
    · rwa [outDeg_eq hu]
    · rwa [inDeg_eq hv, ← he]

section MainResults

variable [Fintype α] {k a : ℕ} {R : Multiset (List α)} {U : Finset (List α)}

/-- **String-centric characterization of maximal unitigs.** Let `k ≥ 2` and `a ≥ 1`, let `R` be a
multiset of strings over a finite alphabet and `U` a finite set of strings, and let `K` be the set
of `k`-mers of `R` that occur at least `a` times (`solidKmers k a R`; all `k`-mers of `R` when
`a = 1`). Then `U` satisfies the conditions of Definition 1 without reverse complements
(`IsMaximalUnitigSet k a R U`) exactly when no unitig of the de Bruijn graph of `K` is circular and
`U` is the set of strings spelled by the unitigs of `K` (`CompactedDeBruijn.unitigs`).

This statement is derived here, not taken from the source. The source asserts that its
string-centric conditions describe exactly the maximal unitigs, without the clause that no unitig
is circular. That overlooks isolated cycles, cycles of nodes of in- and out-degree one: at the ends
of a string covering one, condition 3 fails, so then no set satisfies the conditions. The clause
corrects the source's claim.

Source: A. Cracco, A. I. Tomescu, "Extremely fast construction and querying of compacted and
colored de Bruijn graphs with GGCAT", Genome Research 33(7) (2023) 1198-1207, Methods,
Preliminaries (maximal unitigs and their string-centric definition, the claim corrected here) and
Definition 1. -/
theorem isMaximalUnitigSet_iff (hk : 2 ≤ k) (ha : 1 ≤ a) :
    IsMaximalUnitigSet k a R U ↔
      (∀ p, IsUnitig (solidKmers k a R) p → ¬IsCircular (solidKmers k a R) p) ∧
        U = (unitigs (solidKmers k a R)).image spell := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  constructor
  · exact forward ha
  · rintro ⟨hnc, rfl⟩
    exact backward ha hnc

/-- **Maximal unitigs cover each solid `k`-mer exactly once.** Let `k ≥ 2` and `a ≥ 1`, and let
`U` satisfy the conditions of Definition 1 without reverse complements for the multiset `R`
(`IsMaximalUnitigSet k a R U`). Then every string `q` of length `k` with `a ≤ occ q R` occurs
exactly once in `U`: `occ q U.val = 1`.

Source: A. Cracco, A. I. Tomescu, "Extremely fast construction and querying of compacted and
colored de Bruijn graphs with GGCAT", Genome Research 33(7) (2023) 1198-1207, Methods,
Preliminaries (the maximal unitigs partition the `k`-mers of `R`). -/
theorem occ_eq_one_of_isMaximalUnitigSet (hk : 2 ≤ k) (ha : 1 ≤ a)
    (hU : IsMaximalUnitigSet k a R U) {q : List α} (hq : q.length = k) (hqR : a ≤ occ q R) :
    occ q U.val = 1 := by
  obtain ⟨hnc, hUeq⟩ := (isMaximalUnitigSet_iff hk ha).1 hU
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hKl : ∀ w ∈ solidKmers (n + 1) a R, w.length = n + 1 :=
    fun w hw => ((mem_solidKmers ha).1 hw).1
  have hge := (hU.2.1 q hq).1 hqR
  have hle : occ q U.val ≤ 1 := by
    refine occ_le_one fun x hx y hy i j hi hxi hj hyj => ?_
    rw [hUeq, Finset.mem_image] at hx hy
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨p', hp', rfl⟩ := hy
    rw [mem_unitigs] at hp hp'
    obtain ⟨hpk, hpl⟩ := kmers_spell_unitig hKl hp
    obtain ⟨hpk', hpl'⟩ := kmers_spell_unitig hKl hp'
    rw [hq] at hi hxi hj hyj
    have hip : i < p.length := by omega
    have hjp : j < p'.length := by omega
    have e1 : p[i] = q :=
      ((List.getElem_of_eq hpk.symm hip).trans (getElem_kmers _ _ _ _)).trans hxi
    have e2 : p'[j] = q :=
      ((List.getElem_of_eq hpk'.symm hjp).trans (getElem_kmers _ _ _ _)).trans hyj
    obtain ⟨rfl, rfl⟩ := eq_of_getElem_eq hp hp' (hnc p hp) (hnc p' hp') hip hjp (e1.trans e2.symm)
    exact ⟨rfl, rfl⟩
  omega

/-- **At most one set satisfies the conditions.** For `k ≥ 2` and `a ≥ 1`, two finite sets `U`
and `U'` of strings that both satisfy the conditions of Definition 1 without reverse complements
for the multiset `R` (`IsMaximalUnitigSet k a R U`, `IsMaximalUnitigSet k a R U'`) are equal.

Source: A. Cracco, A. I. Tomescu, "Extremely fast construction and querying of compacted and
colored de Bruijn graphs with GGCAT", Genome Research 33(7) (2023) 1198-1207, Methods,
Preliminaries (the set of all maximal unitigs). -/
theorem eq_of_isMaximalUnitigSet (hk : 2 ≤ k) (ha : 1 ≤ a) {U' : Finset (List α)}
    (hU : IsMaximalUnitigSet k a R U) (hU' : IsMaximalUnitigSet k a R U') : U = U' :=
  ((isMaximalUnitigSet_iff hk ha).1 hU).2.trans ((isMaximalUnitigSet_iff hk ha).1 hU').2.symm

/-- **Canonical maximal unitigs keep the solid canonical `k`-mers.** Let `c` be the complement map
of the alphabet and let `U` satisfy Definition 1 for the multiset `R` with `k`-mer size `k` and
abundance threshold `a` (`IsCanonicalMaximalUnitigSet c k a R U`). Then a string `q` of length
`k` or its reverse complement `(q.map c).reverse` occurs in a string of `U` exactly when
`a ≤ occCn c q R`.

Source: A. Cracco, A. I. Tomescu, "Extremely fast construction and querying of compacted and
colored de Bruijn graphs with GGCAT", Genome Research 33(7) (2023) 1198-1207, Methods,
Definition 1 (Condition 1, same canonical `k`-mer multiset with abundances). -/
theorem exists_mem_kmers_iff_of_isCanonicalMaximalUnitigSet {c : α → α}
    (hU : IsCanonicalMaximalUnitigSet c k a R U) {q : List α} (hq : q.length = k) :
    (∃ x ∈ U, q ∈ kmers k x ∨ (q.map c).reverse ∈ kmers k x) ↔ a ≤ occCn c q R := by
  rw [hU.2.2.1 q hq]
  have hl : ((q.map c).reverse).length = k := by simp [hq]
  have h1 := one_le_occ_iff (q := q) (U := U)
  have h2 := one_le_occ_iff (q := (q.map c).reverse) (U := U)
  rw [hq] at h1
  rw [hl] at h2
  unfold occCn
  split_ifs with hp
  · rw [h1]
    constructor
    · rintro ⟨x, hx, h | h⟩
      · exact ⟨x, hx, h⟩
      · exact ⟨x, hx, by rw [hp]; exact h⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨x, hx, Or.inl h⟩
  · constructor
    · rintro ⟨x, hx, h | h⟩
      · have := h1.2 ⟨x, hx, h⟩; omega
      · have := h2.2 ⟨x, hx, h⟩; omega
    · intro h
      rcases Nat.eq_zero_or_pos (occ q U.val) with h0 | h0
      · obtain ⟨x, hx, hx'⟩ := h2.1 (by omega)
        exact ⟨x, hx, Or.inr hx'⟩
      · obtain ⟨x, hx, hx'⟩ := h1.1 h0
        exact ⟨x, hx, Or.inl hx'⟩

end MainResults

end Cslib.Bioinformatics.Assembly.CanonicalMaximalUnitigs
