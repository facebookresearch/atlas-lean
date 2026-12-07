/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Sublists
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# The longest run subsequence problem

Strings over an alphabet `α` are lists `List α`, with positions counted from `0`. For a symbol
`a`, an `a`-run of a string `R` is a maximal block of consecutive positions `i, …, j - 1` that
all carry `a` (`IsRunAt R a i j`). A run string has at most one `a`-run for every symbol `a`
(`IsRunString`), and a run subsequence of a string `S` is a subsequence of `S` (Mathlib's
`List.Sublist`) that is a run string (`IsRunSubseq`). Longest Run Subsequence (LRS) asks, for a
string `S` and a number `k`, whether `S` has a run subsequence of length `k`
(`HasRunSubseqOfLength`); its optimization form asks for a run subsequence of largest length
(`IsLongestRunSubseq`). Over the symbols `ℕ`, the decision form is the decision problem `lrsDec`
on bitstrings, read through the repository's canonical bitstring encoding of pairs `(S, k)`.

## Main definitions

* `IsRunAt`, `IsRunString`, `OccurrencesContiguous`: runs of a symbol, run strings, and
  contiguity of the occurrences of every symbol.
* `IsRunSubseq`, `HasRunSubseqOfLength`, `IsLongestRunSubseq`: run subsequences and the
  decision and optimization forms of LRS.
* `exampleString`, `exampleSolution`: the strings `abacaabbab` and `aaaabbb`.
* `lrsKernel`: the kernelization map for the solution length `k`.
* `lrsDec`: LRS over the symbols `ℕ` as a decision problem on bitstrings.

## Main results

* `isRunString_iff_occurrencesContiguous`: a string is a run string exactly when, for all
  positions `i < j < l` whose symbols at `i` and `l` agree, the symbol at `j` is the same.
* `hasRunSubseqOfLength_iff_exists_le`: a string has a run subsequence of length `k` exactly when
  it has a run subsequence of length at least `k`.
* `exampleString_longestRunSubseq`: `aaaabbb` is a longest run subsequence of `abacaabbab`, and
  every longest run subsequence of `abacaabbab` equals `aaaabbb`, contains no `c`, and contains
  each symbol of `abacaabbab` fewer times than `abacaabbab` does.
* `hasRunSubseqOfLength_of_le_count`: if some symbol occurs at least `k` times in `S`, then `S`
  has a run subsequence of length `k`.
* `hasRunSubseqOfLength_of_le_card_toFinset`: if `S` has at least `k` distinct symbols, then `S`
  has a run subsequence of length `k`.
* `length_lt_sq_of_count_lt`: if every symbol of `S` occurs fewer than `k` times in `S` and `S`
  has fewer than `k` distinct symbols, then `S` has fewer than `k ^ 2` positions.
* `lrsKernel_spec`: for every string `S` and number `k`, the pair `(S', k') = lrsKernel S k` is
  an instance of LRS with the same answer as `(S, k)`, where `S'` is a string of at most `k²`
  symbols (`S'.length ≤ k ^ 2`) and `k' ≤ k`.

Source: R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity
results", 32nd Annual Symposium on Combinatorial Pattern Matching (CPM 2021), LIPIcs 191,
14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2), Abstract and Section 2
(Problem Definition, the example that follows it, and Observation 6 with its proof);
S. Schrinner, M. Goel, M. Wulfert, P. Spohr, K. Schneeberger and G. W. Klau, "The longest run
subsequence problem", 20th International Workshop on Algorithms in Bioinformatics (WABI 2020),
LIPIcs 172, 6:1–6:13, doi:10.4230/LIPIcs.WABI.2020.6, Problem 1 and Section 3.
-/

@[expose] public section

namespace Cslib.Bioinformatics.LongestRunSubsequence

open MetaMathlibExt.BitstringEncoding (bitDecode)
open MetaMathlibExt.ComplexityTheory (DecisionProblem)

variable {α : Type*}

/-- **Runs of a symbol in a string.** For a string `R : List α`, a symbol `a` and positions
`i j : ℕ` (counted from `0`), `IsRunAt R a i j` says that the positions `i, …, j - 1` form an
`a`-run of `R`: `i < j`, every position `t` with `i ≤ t < j` carries `a`, the position `i - 1`
does not carry `a` when `i ≠ 0`, and the position `j` does not carry `a`. Positions are read
with `R[t]?`, which is `none` for `t ≥ R.length`.

Source: R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity
results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2),
Abstract (a run is a maximum substring of consecutive identical symbols) and Section 2, Problem
Definition. -/
def IsRunAt (R : List α) (a : α) (i j : ℕ) : Prop :=
  i < j ∧ (∀ t < j, i ≤ t → R[t]? = some a) ∧ (i = 0 ∨ R[i - 1]? ≠ some a) ∧ R[j]? ≠ some a

/-- **Run strings.** A string `R : List α` is a run string when it has at most one `a`-run for
every symbol `a`: for all `i j i' j' : ℕ`, if `IsRunAt R a i j` and `IsRunAt R a i' j'`, then
`i = i'` and `j = j'`.

Source: R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity
results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2),
Section 2, Problem Definition (a run subsequence contains at most one run for each symbol). -/
def IsRunString (R : List α) : Prop :=
  ∀ (a : α) (i j i' j' : ℕ), IsRunAt R a i j → IsRunAt R a i' j' → i = i' ∧ j = j'

/-- **Contiguous occurrences of every symbol.** A string `R : List α` has contiguous
occurrences when, for all positions `i < j < l < R.length` with `R[i]? = R[l]?`, also
`R[j]? = R[i]?`.

Source: S. Schrinner, M. Goel, M. Wulfert, P. Spohr, K. Schneeberger and G. W. Klau, "The
longest run subsequence problem", WABI 2020, LIPIcs 172, 6:1–6:13,
doi:10.4230/LIPIcs.WABI.2020.6, Problem 1. -/
def OccurrencesContiguous (R : List α) : Prop :=
  ∀ l < R.length, ∀ j < l, ∀ i < j, R[i]? = R[l]? → R[j]? = R[i]?

/-- **Run subsequences.** A string `R : List α` is a run subsequence of a string `S : List α`
when `R` is a subsequence of `S` (`R.Sublist S`: `R` is obtained from `S` by deleting some
positions) and `R` is a run string.

Source: R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity
results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2),
Section 2, Problem Definition. -/
def IsRunSubseq (R S : List α) : Prop :=
  R.Sublist S ∧ IsRunString R

/-- **Longest Run Subsequence, decision form.** For a string `S : List α` and a number `k : ℕ`,
`HasRunSubseqOfLength S k` says that there is a run subsequence `R` of `S` with
`R.length = k`.

Source: R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity
results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2),
Section 2, Problem Definition (the problem Longest Run Subsequence). -/
def HasRunSubseqOfLength (S : List α) (k : ℕ) : Prop :=
  ∃ R, IsRunSubseq R S ∧ R.length = k

/-- **Longest run subsequences.** A string `R : List α` is a longest run subsequence of a string
`S : List α` when `R` is a run subsequence of `S` and every run subsequence `R'` of `S` has
`R'.length ≤ R.length`.

Source: S. Schrinner, M. Goel, M. Wulfert, P. Spohr, K. Schneeberger and G. W. Klau, "The
longest run subsequence problem", WABI 2020, LIPIcs 172, 6:1–6:13,
doi:10.4230/LIPIcs.WABI.2020.6, Problem 1. -/
def IsLongestRunSubseq (R S : List α) : Prop :=
  IsRunSubseq R S ∧ ∀ R', IsRunSubseq R' S → R'.length ≤ R.length

private lemma lt_length_of_getElem?_eq_some {R : List α} {i : ℕ} {a : α} (h : R[i]? = some a) :
    i < R.length := by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  simp at h

private lemma exists_isRunAt {R : List α} {i : ℕ} {a : α} (h : R[i]? = some a) :
    ∃ s e, s ≤ i ∧ i < e ∧ IsRunAt R a s e := by
  classical
  have hlen := lt_length_of_getElem?_eq_some h
  have he : ∃ t, i ≤ t ∧ R[t]? ≠ some a :=
    ⟨R.length, hlen.le, by rw [List.getElem?_eq_none le_rfl]; simp⟩
  have hs : ∃ s, s ≤ i ∧ ∀ t, s ≤ t → t ≤ i → R[t]? = some a :=
    ⟨i, le_rfl, fun t h1 h2 => by rw [show t = i by omega]; exact h⟩
  have hie : i ≤ Nat.find he := (Nat.find_spec he).1
  have hne : R[Nat.find he]? ≠ some a := (Nat.find_spec he).2
  have hmid : ∀ t, i ≤ t → t < Nat.find he → R[t]? = some a := fun t h1 h2 => by
    by_contra hc
    exact Nat.find_min he h2 ⟨h1, hc⟩
  have hsi : Nat.find hs ≤ i := (Nat.find_spec hs).1
  have hleft : ∀ t, Nat.find hs ≤ t → t ≤ i → R[t]? = some a := (Nat.find_spec hs).2
  have hie' : i < Nat.find he := by
    rcases hie.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      apply hne
      rw [← h1]
      exact h
  refine ⟨Nat.find hs, Nat.find he, hsi, hie', lt_of_le_of_lt hsi hie', ?_, ?_, hne⟩
  · intro t ht1 ht2
    rcases le_or_gt t i with hti | hti
    · exact hleft t ht2 hti
    · exact hmid t hti.le ht1
  · rcases Nat.eq_zero_or_pos (Nat.find hs) with h0 | h0
    · exact Or.inl h0
    · refine Or.inr fun hc => ?_
      have : Nat.find hs ≤ Nat.find hs - 1 := Nat.find_min' hs ⟨by omega, fun t h1 h2 => by
        rcases (show t = Nat.find hs - 1 ∨ Nat.find hs ≤ t by omega) with ht | ht
        · rw [ht]
          exact hc
        · exact hleft t ht h2⟩
      omega

/-- **Run strings are the strings with contiguous occurrences.** For every string `R : List α`,
`R` has at most one `a`-run for every symbol `a` exactly when, for all positions
`i < j < l < R.length` with `R[i]? = R[l]?`, also `R[j]? = R[i]?`.

Source: R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity
results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2),
Section 2, Problem Definition; S. Schrinner, M. Goel, M. Wulfert, P. Spohr, K. Schneeberger and
G. W. Klau, "The longest run subsequence problem", WABI 2020, LIPIcs 172, 6:1–6:13,
doi:10.4230/LIPIcs.WABI.2020.6, Problem 1. -/
theorem isRunString_iff_occurrencesContiguous (R : List α) :
    IsRunString R ↔ OccurrencesContiguous R := by
  constructor
  · intro hR l hl j hjl i hij hil
    by_contra hne
    obtain ⟨a, ha⟩ : ∃ a, R[i]? = some a := ⟨R[i], List.getElem?_eq_getElem (by omega)⟩
    have hla : R[l]? = some a := by rw [← hil]; exact ha
    obtain ⟨s, e, hs, -, hrun⟩ := exists_isRunAt ha
    obtain ⟨s', e', hs', hle', hrun'⟩ := exists_isRunAt hla
    have hjs' : j < s' := by
      by_contra hc
      have hj : R[j]? = some a := hrun'.2.1 j (by omega) (by omega)
      exact hne (by rw [hj, ha])
    have := (hR a s e s' e' hrun hrun').1
    omega
  · intro hR a
    have key : ∀ i j i' j', IsRunAt R a i j → IsRunAt R a i' j' → ¬ i < i' := by
      intro i j i' j' h h' hlt
      obtain ⟨hij, hin, -, hj⟩ := h
      obtain ⟨hij', hin', hl', -⟩ := h'
      have hi'1 : R[i' - 1]? ≠ some a := hl'.resolve_left (by omega)
      by_cases hc : i' - 1 < j
      · exact hi'1 (hin (i' - 1) hc (by omega))
      · have hi'a : R[i']? = some a := hin' i' hij' le_rfl
        have hia : R[i]? = some a := hin i hij le_rfl
        have hlen : i' < R.length := lt_length_of_getElem?_eq_some hi'a
        have := hR i' hlen j (by omega) i hij (by rw [hia, hi'a])
        exact hj (by rw [this, hia])
    intro i j i' j' h h'
    have hii : i = i' := by
      rcases lt_trichotomy i i' with hlt | heq | hgt
      · exact absurd hlt (key _ _ _ _ h h')
      · exact heq
      · exact absurd hgt (key _ _ _ _ h' h)
    subst hii
    refine ⟨rfl, ?_⟩
    obtain ⟨hij, hin, -, hj⟩ := h
    obtain ⟨hij', hin', -, hj'⟩ := h'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hj (hin' j hlt hij.le)
    · exact hj' (hin j' hgt hij'.le)

/-- **Run subsequences of a given length through all subsequences.** For a string
`S : List α` and a number `k : ℕ`, `S` has a run subsequence of length `k` exactly when some
member `R` of `S.sublists` (the list of all subsequences of `S`) is a run string with
`R.length = k`.

Source: R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity
results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2),
Section 2, Problem Definition. -/
theorem hasRunSubseqOfLength_iff_sublists (S : List α) (k : ℕ) :
    HasRunSubseqOfLength S k ↔ ∃ R ∈ S.sublists, IsRunString R ∧ R.length = k := by
  simp only [HasRunSubseqOfLength, IsRunSubseq, List.mem_sublists, and_assoc]

/-- **Longest run subsequences through all subsequences.** For strings `R S : List α`, `R` is
a longest run subsequence of `S` exactly when `R` is a run subsequence of `S` and every
member `R'` of `S.sublists` (the list of all subsequences of `S`) that is a run string has
`R'.length ≤ R.length`.

Source: S. Schrinner, M. Goel, M. Wulfert, P. Spohr, K. Schneeberger and G. W. Klau, "The
longest run subsequence problem", WABI 2020, LIPIcs 172, 6:1–6:13,
doi:10.4230/LIPIcs.WABI.2020.6, Problem 1. -/
theorem isLongestRunSubseq_iff_sublists (R S : List α) :
    IsLongestRunSubseq R S ↔
      IsRunSubseq R S ∧ ∀ R' ∈ S.sublists, IsRunString R' → R'.length ≤ R.length := by
  simp only [IsLongestRunSubseq, IsRunSubseq, List.mem_sublists, and_imp]

section Decidable

variable [DecidableEq α]

instance instDecidableIsRunAt (R : List α) (a : α) (i j : ℕ) : Decidable (IsRunAt R a i j) :=
  inferInstanceAs (Decidable (i < j ∧ (∀ t < j, i ≤ t → R[t]? = some a) ∧
    (i = 0 ∨ R[i - 1]? ≠ some a) ∧ R[j]? ≠ some a))

instance instDecidableOccurrencesContiguous (R : List α) :
    Decidable (OccurrencesContiguous R) :=
  inferInstanceAs (Decidable (∀ l < R.length, ∀ j < l, ∀ i < j, R[i]? = R[l]? → R[j]? = R[i]?))

instance instDecidableIsRunString (R : List α) : Decidable (IsRunString R) :=
  decidable_of_iff _ (isRunString_iff_occurrencesContiguous R).symm

instance instDecidableIsRunSubseq (R S : List α) : Decidable (IsRunSubseq R S) :=
  inferInstanceAs (Decidable (R.Sublist S ∧ IsRunString R))

instance instDecidableHasRunSubseqOfLength (S : List α) (k : ℕ) :
    Decidable (HasRunSubseqOfLength S k) :=
  decidable_of_iff _ (hasRunSubseqOfLength_iff_sublists S k).symm

instance instDecidableIsLongestRunSubseq (R S : List α) : Decidable (IsLongestRunSubseq R S) :=
  decidable_of_iff _ (isLongestRunSubseq_iff_sublists R S).symm

end Decidable

private lemma isRunString_nil : IsRunString ([] : List α) :=
  (isRunString_iff_occurrencesContiguous []).mpr fun _ hl => absurd hl (Nat.not_lt_zero _)

private lemma occurrencesContiguous_take {R : List α} (h : OccurrencesContiguous R) (k : ℕ) :
    OccurrencesContiguous (R.take k) := by
  intro l hl j hjl i hij hil
  simp only [List.length_take] at hl
  simp only [List.getElem?_take, show i < k by omega, show j < k by omega,
    show l < k by omega, ↓reduceIte] at hil ⊢
  exact h l (by omega) j hjl i hij hil

private lemma occurrencesContiguous_replicate (n : ℕ) (a : α) :
    OccurrencesContiguous (List.replicate n a) := by
  intro _l hl j hjl i hij _
  simp only [List.length_replicate] at hl
  simp only [List.getElem?_replicate, show j < n by omega, show i < n by omega, ↓reduceIte]

private lemma occurrencesContiguous_of_nodup {R : List α} (h : R.Nodup) :
    OccurrencesContiguous R := by
  intro l hl j hjl i hij hil
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hl] at hil
  have := (h.getElem_inj_iff).mp (Option.some_injective _ hil)
  omega

/-- **Run subsequences of length exactly k and at least k.** For a string `S : List α` and a
number `k : ℕ`, `S` has a run subsequence of length `k` exactly when `S` has a run subsequence
`R` with `k ≤ R.length`.

Source: S. Schrinner, M. Goel, M. Wulfert, P. Spohr, K. Schneeberger and G. W. Klau, "The
longest run subsequence problem", WABI 2020, LIPIcs 172, 6:1–6:13,
doi:10.4230/LIPIcs.WABI.2020.6, Section 3 (the decision version dLRS asks for length at least
`k`); R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity results",
CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2),
Section 2, Problem Definition (length `k`). -/
theorem hasRunSubseqOfLength_iff_exists_le (S : List α) (k : ℕ) :
    HasRunSubseqOfLength S k ↔ ∃ R, IsRunSubseq R S ∧ k ≤ R.length := by
  constructor
  · rintro ⟨R, hR, rfl⟩
    exact ⟨R, hR, le_rfl⟩
  · rintro ⟨R, ⟨hsub, hrun⟩, hk⟩
    refine ⟨R.take k, ⟨(List.take_sublist k R).trans hsub, ?_⟩, ?_⟩
    · rw [isRunString_iff_occurrencesContiguous] at hrun ⊢
      exact occurrencesContiguous_take hrun k
    · rw [List.length_take]
      omega

/-- **The example string abacaabbab.** The string `abacaabbab` of Dondi and Sikora, as the list
of characters `a, b, a, c, a, a, b, b, a, b`.

Source: R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity
results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2),
Section 2, the example after the problem definition. -/
def exampleString : List Char :=
  ['a', 'b', 'a', 'c', 'a', 'a', 'b', 'b', 'a', 'b']

/-- **The example solution aaaabbb.** The string `aaaabbb` of Dondi and Sikora, as the list of
characters `a, a, a, a, b, b, b`.

Source: R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity
results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2),
Section 2, the example after the problem definition. -/
def exampleSolution : List Char :=
  ['a', 'a', 'a', 'a', 'b', 'b', 'b']

/-- **The unique longest run subsequence of abacaabbab.** The string `aaaabbb` is a longest
run subsequence of `abacaabbab`. Every longest run subsequence `R` of `abacaabbab` equals `aaaabbb`,
does not contain the symbol `c`, and contains each symbol `x` of `abacaabbab` fewer times than
`abacaabbab` does: `R.count x < exampleString.count x`. So no run of an optimal run subsequence
of `abacaabbab` contains all occurrences of its symbol in `abacaabbab`, and the symbol `c` of
`abacaabbab` occurs in no optimal run subsequence.

Source: R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity
results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2),
Section 2, the example after the problem definition. -/
theorem exampleString_longestRunSubseq :
    IsLongestRunSubseq exampleSolution exampleString ∧
      ∀ R, IsLongestRunSubseq R exampleString →
        R = exampleSolution ∧ 'c' ∉ R ∧
          ∀ x ∈ exampleString, R.count x < exampleString.count x := by
  have hbound : ∀ R ∈ exampleString.sublists, 7 < R.length → ¬ IsRunString R := by
    decide +kernel
  have huniq : ∀ R ∈ exampleString.sublists, R.length = 7 → IsRunString R →
      R = exampleSolution := by
    decide +kernel
  have hsol : IsRunSubseq exampleSolution exampleString := by decide +kernel
  have hopt : IsLongestRunSubseq exampleSolution exampleString := by
    refine ⟨hsol, fun R' hR' => ?_⟩
    by_contra hc
    exact hbound R' (List.mem_sublists.mpr hR'.1) (by simpa [exampleSolution] using hc) hR'.2
  have hcount : ∀ x ∈ exampleString, exampleSolution.count x < exampleString.count x := by
    have hall : exampleString.all
        (fun x => decide (exampleSolution.count x < exampleString.count x)) = true := by
      decide
    exact fun x hx => of_decide_eq_true (List.all_eq_true.mp hall x hx)
  refine ⟨hopt, fun R hR => ?_⟩
  have h7 : exampleSolution.length ≤ R.length := hR.2 exampleSolution hsol
  have hle : R.length ≤ exampleSolution.length := hopt.2 R hR.1
  have hlen : exampleSolution.length = 7 := rfl
  have hR' : R = exampleSolution :=
    huniq R (List.mem_sublists.mpr hR.1.1) (by omega) hR.1.2
  subst hR'
  exact ⟨rfl, by decide, hcount⟩

/-- **A run subsequence of length k from a frequent symbol.** For symbols with decidable
equality, a string `S : List α`, a symbol `a` and a number `k : ℕ` with `k ≤ S.count a`, the
string `S` has a run subsequence of length `k`.

(The proof constructs the run subsequence `List.replicate k a`.)

Source: R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity
results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2),
Section 2, proof of Observation 6. -/
theorem hasRunSubseqOfLength_of_le_count [DecidableEq α] {S : List α} {a : α} {k : ℕ}
    (h : k ≤ S.count a) : HasRunSubseqOfLength S k :=
  ⟨List.replicate k a, ⟨List.replicate_sublist_iff.mpr h,
    (isRunString_iff_occurrencesContiguous _).mpr (occurrencesContiguous_replicate k a)⟩,
    List.length_replicate⟩

/-- **A run subsequence of length k from k distinct symbols.** For symbols with decidable
equality, a string `S : List α` and a number `k : ℕ` such that `S` has at least `k` distinct
symbols (`k ≤ S.toFinset.card`), the string `S` has a run subsequence of length `k`.

(The proof constructs the run subsequence `S.dedup.take k`, made of one occurrence of each of
`k` distinct symbols of `S`.)

Source: R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity
results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2),
Section 2, proof of Observation 6. -/
theorem hasRunSubseqOfLength_of_le_card_toFinset [DecidableEq α] {S : List α} {k : ℕ}
    (h : k ≤ S.toFinset.card) : HasRunSubseqOfLength S k := by
  rw [List.card_toFinset] at h
  refine ⟨S.dedup.take k, ⟨(List.take_sublist k _).trans (List.dedup_sublist S), ?_⟩, ?_⟩
  · rw [isRunString_iff_occurrencesContiguous]
    exact occurrencesContiguous_of_nodup
      (List.Nodup.sublist (List.take_sublist k _) (List.nodup_dedup S))
  · rw [List.length_take]
    omega

/-- **Length bound for strings with few and rare symbols.** For symbols with decidable
equality, a string `S : List α` and a number `k : ℕ`, if every symbol `a` of `S` has
`S.count a < k` and `S` has fewer than `k` distinct symbols (`S.toFinset.card < k`), then
`S.length < k ^ 2`.

Source: R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity
results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2),
Section 2, proof of Observation 6. -/
theorem length_lt_sq_of_count_lt [DecidableEq α] {S : List α} {k : ℕ}
    (hcount : ∀ a ∈ S, S.count a < k) (hcard : S.toFinset.card < k) : S.length < k ^ 2 := by
  have hsum : ∑ a ∈ S.toFinset, S.count a = S.length := List.sum_toFinset_count_eq_length S
  have hle : ∑ a ∈ S.toFinset, S.count a ≤ S.toFinset.card * (k - 1) := by
    have := Finset.sum_le_card_nsmul S.toFinset (fun a => S.count a) (k - 1)
      (fun a ha => by have := hcount a (List.mem_toFinset.mp ha); omega)
    simpa using this
  have hk : S.toFinset.card * (k - 1) ≤ (k - 1) * (k - 1) := Nat.mul_le_mul_right _ (by omega)
  have hsq : (k - 1) * (k - 1) < k ^ 2 := by
    rw [pow_two]
    exact Nat.mul_self_lt_mul_self (by omega)
  omega

/-- **Kernelization map for the solution length.** For symbols with decidable equality, a string
`S : List α` and a number `k : ℕ`, `lrsKernel S k` is the pair `([], 0)` when some symbol `a` of
`S` has `k ≤ S.count a` or when `k ≤ S.toFinset.card`, and the pair `(S, k)` otherwise.

Source: R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity
results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2),
Section 2, proof of Observation 6. -/
def lrsKernel [DecidableEq α] (S : List α) (k : ℕ) : List α × ℕ :=
  if (∃ a ∈ S, k ≤ S.count a) ∨ k ≤ S.toFinset.card then ([], 0) else (S, k)

/-- **A kernel of at most k² symbols for longest run subsequence.** For symbols with decidable
equality, a string `S : List α` and a number `k : ℕ`, write `(S', k') = lrsKernel S k`. Then `S`
has a run subsequence of length `k` exactly when `S'` has a run subsequence of length `k'`;
moreover `S'` is a string of at most `k²` symbols, `S'.length ≤ k ^ 2` (a count of symbols, not
a length in bits), and `k' ≤ k`.

Source: R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity
results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2),
Section 2, Observation 6 and its proof. -/
theorem lrsKernel_spec [DecidableEq α] (S : List α) (k : ℕ) :
    (HasRunSubseqOfLength S k ↔ HasRunSubseqOfLength (lrsKernel S k).1 (lrsKernel S k).2) ∧
      (lrsKernel S k).1.length ≤ k ^ 2 ∧ (lrsKernel S k).2 ≤ k := by
  unfold lrsKernel
  split_ifs with h
  · refine ⟨⟨fun _ => ⟨[], ⟨List.Sublist.slnil, isRunString_nil⟩, rfl⟩, fun _ => ?_⟩,
      by simp, by simp⟩
    rcases h with ⟨a, -, ha⟩ | h
    · exact hasRunSubseqOfLength_of_le_count ha
    · exact hasRunSubseqOfLength_of_le_card_toFinset h
  · refine ⟨Iff.rfl, ?_, le_rfl⟩
    simp only [not_or, not_exists, not_and, not_le] at h
    exact (length_lt_sq_of_count_lt h.1 h.2).le

/-- **Longest run subsequence as a bitstring decision problem.** Pairs `(S, k)` of a string
`S : List ℕ` and a number `k : ℕ` are read from bitstrings with the repository's canonical
bitstring decoding `bitDecode`. The decision problem `lrsDec` accepts a bitstring `x` when `x`
decodes to a pair `(S, k)` with `HasRunSubseqOfLength S k`, and rejects every other bitstring,
including those that do not decode.

Source: R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity
results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2),
Section 2, Problem Definition (the problem Longest Run Subsequence). -/
def lrsDec : DecisionProblem := fun x =>
  match bitDecode (α := List ℕ × ℕ) x with
  | some p => decide (HasRunSubseqOfLength p.1 p.2)
  | none => false

end Cslib.Bioinformatics.LongestRunSubsequence

end
