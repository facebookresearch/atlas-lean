/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Indexing.SearchSchemes

/-!
# Checking search schemes and extending exact seeds

`Indexing.SearchSchemes` supplies the connected search orders, cumulative bounds, losslessness
for Hamming and edit distance, the three-search example for two errors, and the pigeonhole
scheme. Here `uncoveredDistributions` checks a finite list of those searches by enumerating
only error vectors within budget. An empty result certifies losslessness; a member is a
counterexample.

For the pigeonhole scheme, a particular search accepts exactly when its first part is error-free
and the total error count is within budget. The two occurrence criteria below use the *same*
part as the FM-index hit and as the starting part of the accepting search. A Hamming occurrence
uses fixed part offsets; for an edit occurrence, the offset is in the aligned text pieces.
These are correctness statements, not running-time bounds for an index.

Source: L. Renders, K. Marchal and J. Fostier, *Dynamic partitioning of search patterns for
approximate pattern matching using search schemes*, iScience 24(7) (2021), 102687,
Introduction (searches, error distributions and the pigeonhole strategy).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Cslib.Bioinformatics.Indexing.SearchSchemes

open Cslib.Algorithms.Lean
open Cslib.Bioinformatics.Filtering.CircularFragmentFilter

/-- Enumerate the vectors of $p$ natural error counts with budget $k$. With no parts, return the
single empty vector. Otherwise choose the first count $a$ with $0 \le a \le k$ and enumerate the
tail with budget $k - a$. Source: Renders, Marchal and Fostier (2021), Introduction, error
distributions; the remaining-budget recursion is given here. -/
def errorDistributions : (p k : ℕ) → List (Fin p → ℕ)
  | 0, _ => [Fin.elim0]
  | p + 1, k => (List.range (k + 1)).flatMap fun a =>
      (errorDistributions p (k - a)).map (fun tail => Fin.cons a tail)

/-- A vector $e$ of $p$ natural error counts occurs in the enumeration with budget $k$ exactly
when its sum is at most $k$, including zero parts or zero budget. Derived here for the
remaining-budget enumeration of the distributions of Renders, Marchal and Fostier (2021),
Introduction. -/
theorem mem_errorDistributions_iff {p k : ℕ} (e : Fin p → ℕ) :
    e ∈ errorDistributions p k ↔ ∑ i, e i ≤ k := by
  induction p generalizing k with
  | zero =>
    rw [errorDistributions, List.mem_singleton]
    exact ⟨fun _ => by simp, fun _ => Subsingleton.elim _ _⟩
  | succ p ih =>
    rw [errorDistributions, List.mem_flatMap, Fin.sum_univ_succ]
    constructor
    · rintro ⟨a, ha, hm⟩
      obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp hm
      have htail := (ih (k := k - a) tail).1 ht
      have hhead := List.mem_range.mp ha
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega
    · intro he
      refine ⟨e 0, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨Fin.tail e, ?_, ?_⟩⟩
      · apply (ih _).2
        change ∑ i : Fin p, e i.succ ≤ k - e 0
        omega
      · funext j
        cases j using Fin.cases <;> rfl

/-- For $p$ parts and budget $k$, filter the remaining-budget enumeration to the vectors that
none of the searches in the input list accepts. Source: Renders, Marchal and Fostier (2021),
Introduction, coverage by searches; the list-valued checker is defined here. -/
def uncoveredDistributions {p : ℕ} (k : ℕ) (searches : List (Search p)) : List (Fin p → ℕ) :=
  (errorDistributions p k).filter fun e => !(searches.any fun s => decide (s.Accepts e))

/-- A natural error vector on $p$ parts is returned by `uncoveredDistributions k searches` if
and only if its sum is at most $k$ and each search in the list rejects it. Derived here from
the coverage definition of Renders, Marchal and Fostier (2021), Introduction. -/
theorem mem_uncoveredDistributions_iff {p k : ℕ} (searches : List (Search p)) (e : Fin p → ℕ) :
    e ∈ uncoveredDistributions k searches ↔ ∑ i, e i ≤ k ∧ ∀ s ∈ searches, ¬s.Accepts e := by
  simp [uncoveredDistributions, mem_errorDistributions_iff]

/-- For any list of searches on $p$ parts, the checker returns the empty list with budget $k$
exactly when the set of searches in the list is a search scheme for $k$ errors. Derived here
for the finite checker from Renders, Marchal and Fostier (2021), Introduction, losslessness. -/
theorem uncoveredDistributions_eq_nil_iff {p k : ℕ} (searches : List (Search p)) :
    uncoveredDistributions k searches = [] ↔ IsSearchScheme k {s | s ∈ searches} := by
  constructor
  · intro h e he
    by_contra hn
    have hm := (mem_uncoveredDistributions_iff searches e).2
      ⟨he, fun s hs ha => hn ⟨s, hs, ha⟩⟩
    simp [h] at hm
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨hbudget, hmiss⟩ := (mem_uncoveredDistributions_iff searches e).1 he
    obtain ⟨s, hs, ha⟩ := h e hbudget
    exact hmiss s hs ha

/-- With $k + 1$ parts, the pigeonhole search starting at part $i$ accepts a natural error vector
$e$ if and only if part $i$ has zero errors and the total is at most $k$. Derived here for a
prescribed starting part from the pigeonhole strategy of Renders, Marchal and Fostier (2021),
Introduction. -/
theorem pigeonholeSearch_accepts_iff {k : ℕ} (i : Fin (k + 1)) (e : Fin (k + 1) → ℕ) :
    (pigeonholeSearch k i).Accepts e ↔ e i = 0 ∧ ∑ j, e j ≤ k := by
  have firstStep : (pigeonholeSearch k i).cumulative e 0 = e i := by
    have hzero : Finset.Iic (0 : Fin (k + 1)) = {0} := by ext j; simp
    have hord : pigeonholeOrder i 0 = i := Fin.ext (by rw [val_pigeonholeOrder]; simp)
    simp [Search.cumulative, hzero, pigeonholeSearch, hord]
  have total : ∑ j, e (pigeonholeOrder i j) = ∑ j, e j := Equiv.sum_comp _ e
  constructor
  · intro h
    have hfirst := (h 0).2
    rw [firstStep] at hfirst
    have hlast := (h (Fin.last k)).2
    have hall : Finset.Iic (Fin.last k) = Finset.univ := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
      exact Nat.le_of_lt_succ j.isLt
    simp only [Search.cumulative, pigeonholeSearch, hall, total] at hlast
    refine ⟨Nat.eq_zero_of_le_zero (by simpa [pigeonholeSearch] using hfirst), ?_⟩
    split at hlast <;> omega
  · rintro ⟨hi, he⟩ t
    refine ⟨Nat.zero_le _, ?_⟩
    by_cases ht : t = 0
    · subst t
      exact (firstStep.trans hi).le.trans (Nat.zero_le _)
    · change (∑ j ∈ Finset.Iic t, e (pigeonholeOrder i j)) ≤ (if t = 0 then 0 else k)
      rw [ite_eq_right ht]
      exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (total.trans_le he)

/-- Over a linearly ordered alphabet, let a pattern consist of $k + 1$ consecutive parts,
possibly empty. At a start $j$ where the pattern fits in the text $T$, its length-matched
window has at most $k$ mismatches exactly when some part $i$ has an FM-index hit at its
pattern offset from $j$ and the pigeonhole search starting at part $i$ accepts the per-part
mismatch counts. Derived here from Renders, Marchal and Fostier (2021), Introduction, exact
seeds followed by approximate extension. -/
theorem hammingLE_iff_indexed_pigeonholeSearch {α : Type*} [LinearOrder α] {k j : ℕ}
    (parts : Fin (k + 1) → List α) (T : List α) (hj : j + (pattern parts).length ≤ T.length) :
    HammingLE k ((T.drop j).take (pattern parts).length) (pattern parts) ↔
      ∃ i, j + partStart parts i ∈ SuffixArrayBWT.occurrences T (parts i) ∧
        (pigeonholeSearch k i).Accepts
          (fun l => hammingErrors (parts l) T (j + partStart parts l)) := by
  constructor
  · intro h
    obtain ⟨i, hm, hhit⟩ := (pigeonhole_principle k parts T).1 j hj h
    refine ⟨i, hhit, (pigeonholeSearch_accepts_iff _ _).2 ⟨?_, ?_⟩⟩
    · have hfit := partStart_add_length_le parts i
      apply Nat.eq_zero_of_le_zero
      apply (hammingLE_take_drop_iff (by omega)).1
      obtain ⟨v, hv⟩ := hm.2
      rw [← hv, List.take_left]
      exact ⟨rfl, by change hammingDist (parts i).get (parts i).get ≤ 0; simp⟩
    · rw [← hammingErrors_pattern]
      exact (hammingLE_take_drop_iff hj).1 h
  · rintro ⟨i, -, ha⟩
    apply (hammingLE_take_drop_iff hj).2
    rw [hammingErrors_pattern]
    exact ((pigeonholeSearch_accepts_iff _ _).1 ha).2

/-- Over a linearly ordered alphabet, let a pattern have $k + 1$ consecutive parts, possibly
empty, and let $a \le b \le |T|$. Its unit-cost edit distance from $T[a, b)$ is at most $k$ if
and only if there is a cut of this factor into $k + 1$ consecutive text pieces and a part $i$
with an FM-index hit at the start of piece $i$, such that the pigeonhole search starting at part
$i$ accepts the edit distances between corresponding parts and pieces. Derived here from the
pigeonhole strategy of Renders, Marchal and Fostier (2021), Introduction; the offsets are
text-piece offsets. -/
theorem editDistance_le_iff_indexed_pigeonholeSearch {α : Type*} [LinearOrder α] {k a b : ℕ}
    (parts : Fin (k + 1) → List α) (T : List α) (hab : a ≤ b) (hb : b ≤ T.length) :
    (editDistance (pattern parts) (T.extract a b)).ret.distance ≤ k ↔
      ∃ (pieces : Fin (k + 1) → List α) (i : Fin (k + 1)), pattern pieces = T.extract a b ∧
        a + partStart pieces i ∈ SuffixArrayBWT.occurrences T (parts i) ∧
        (pigeonholeSearch k i).Accepts
          (fun l => (editDistance (parts l) (pieces l)).ret.distance) := by
  constructor
  · intro h
    obtain ⟨i, pieces, hw, hi, he, -, hhit⟩ := ((pigeonhole_principle k parts T).2 a b hab hb).1 h
    exact ⟨pieces, i, hw, hhit, (pigeonholeSearch_accepts_iff _ _).2
      ⟨(editDistance_eq_zero_iff _ _).2 hi.symm, he⟩⟩
  · rintro ⟨pieces, i, hw, -, hacc⟩
    rw [← hw]
    exact (editDistance_pattern_le parts pieces).trans ((pigeonholeSearch_accepts_iff _ _).1 hacc).2

end Cslib.Bioinformatics.Indexing.SearchSchemes
