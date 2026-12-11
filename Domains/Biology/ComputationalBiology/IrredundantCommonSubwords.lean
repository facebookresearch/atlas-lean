/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.StringMatching.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Card

/-!
# Irredundant common subwords and matching statistics

Comin and Verzotto compare two strings `s₁` and `s₂`, here lists over a type `α` with decidable
equality (for genomes, the alphabet `{A, C, G, T}`), through the matching statistics of `s₁`
against `s₂` and the irredundant common subwords of `s₁` and `s₂`. Positions are counted from `0`,
so position `i` here is position `i + 1` of the source. A word `w` occurs in `s` at position `k`
when `MatchAt w s k` holds (`k ≤ |s|` and `w` is a prefix of `s.drop k`), and `occurrences w s`
lists these positions; both come from `CSLibExt.Algorithms.Lean.StringMatching.Basic`.

* `IsCommonSubword s₁ s₂ w`: `w` is nonempty and occurs in `s₁` and in `s₂`.
* `IsCovered s₁ s₂ s w k`: the occurrence of `w` at position `k` of `s` lies inside an occurrence
  in `s` of another common subword.
* `IsIrredundant s₁ s₂ w` (Definition 1): `w` is a common subword with an occurrence in `s₁` or in
  `s₂` that is not covered. `irredundantSubwords s₁ s₂` is the finite set `I_{s₁, s₂}` of these.
* `IsLeftMaximal` and `IsRightMaximal`: occurrences that cannot be covered from the left, or from
  the right.
* `matchingStatistic s₁ s₂ i`: the matching statistic `l_{s₁}(i)`, the length of the longest
  subword of `s₁` starting at position `i` that occurs in `s₂`.
* `suffixScore w k i` and `superimposedScore s₁ P i`: the score vector `l_w` of the source's proof
  placed on an occurrence of `w` at position `k`, and the largest score at position `i` over the
  occurrences in `s₁` of the words of a finite set `P`.
* `averageCommonSubword s₁ s₂`: the average common subword score, the mean of the matching
  statistics.

## Main results

* `matchingStatistic_eq_superimposedScore` (Proposition 1): at every position `i`, `l_{s₁}(i)` is
  the largest score at `i` over the occurrences in `s₁` of the irredundant common subwords (and `0`
  when none of these occurrences contains `i`). By `superimposedScore_eq_of_subset`, adding further
  common subwords does not change these scores.
* `superimposedScore_lt_matchingStatistic` and `superimposedScore_erase_lt_matchingStatistic`: an
  irredundant common subword `w` with an occurrence at position `k` of `s₁` that is not covered
  cannot be omitted. Every finite set of common subwords without `w` scores less than
  `l_{s₁}(k) = |w|` at position `k`.
* `card_irredundantSubwords_le`: `|I_{s₁, s₂}| ≤ |s₁| + |s₂|`. By `irredundantSubwords_subset`,
  every irredundant common subword is the longest match `(s₁.drop k).take (l_{s₁}(k))` at some
  position `k < |s₁|`, or the longest match of `s₂` against `s₁` at some position `k < |s₂|`.
* `exists_irredundant_cover`: every occurrence of a common subword in `s₁` or in `s₂` lies inside
  an occurrence, in the same string, of an irredundant common subword.
* `not_isCovered_iff` and `isIrredundant_iff`: an occurrence is not covered exactly when it is
  left-maximal and right-maximal, so the irredundant common subwords are the common subwords with
  an occurrence in `s₁` or in `s₂` that is both. `isRightMaximal_iff`, `isLeftMaximal_iff` and
  `exists_not_isCovered_iff` describe these occurrences in `s₁` by the matching statistics:
  position `k` of `s₁` holds an occurrence of a common subword that is not covered exactly when
  `0 < l_{s₁}(k)` and either `k = 0` or `l_{s₁}(k - 1) ≤ l_{s₁}(k)`.
* `averageCommonSubword_eq`: the average common subword score is the mean over the positions of
  `s₁` of the superimposed scores of the irredundant common subwords.

## Implementation notes

* The empty word is not a common subword. Counting it would make it an irredundant common subword
  of two empty strings, against the bound `|I_{s₁, s₂}| ≤ |s₁| + |s₂|`.
* The source justifies the bound by `I_{s₁, s₂}` being a subset of the maximal common subwords.
  Maximal common subwords are not defined here: the bound is proved from
  `irredundantSubwords_subset`.
* The `j`-th letter of an occurrence starting at position `k` is at position `k + j - 1`, so
  `suffixScore w k i` gives position `i` the score `l_w[j] = |w| - j + 1 = |w| - (i - k)` for
  `j = i - k + 1`; the source's proof prints the index condition as `k + j = i`.
* The extraction of `I_{s₁, s₂}` from the generalized suffix tree of `s₁` and `s₂` in time and
  space linear in `|s₁| + |s₂|` is not stated: it needs a machine model. The comparison
  `l_{s₁}(i - 1) ≤ l_{s₁}(i)` that the extraction applies to the matching statistics is the
  criterion of `exists_not_isCovered_iff`.

## References

* M. Comin and D. Verzotto, *Alignment-free phylogeny of whole genomes using underlying subwords*,
  Algorithms for Molecular Biology 7 (2012) 34, <https://doi.org/10.1186/1748-7188-7-34>:
  Background, section Matching statistics (matching statistics, Table 1, the average common
  subword score); Methods, section Irredundant common subwords (Definition 1, the bound `m + n`,
  Proposition 1 and its proof); Methods, section Efficient computation of underlying subwords,
  Discovery of the irredundant common subwords (left- and right-maximal occurrences).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.IrredundantCommonSubwords

open scoped List
open Cslib.Algorithms.Lean.StringMatching (MatchAt occurrences mem_occurrences_iff)

variable {α : Type*}

/-- **Common subword.** For lists `s₁` and `s₂`, a list `w` is a common subword of `s₁` and `s₂`
when it is nonempty and occurs in both, that is, when it is an infix (a contiguous sublist, `<:+:`)
of `s₁` and of `s₂`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Definition 1 (common subwords of
`s₁` and `s₂`). -/
def IsCommonSubword (s₁ s₂ w : List α) : Prop :=
  w ≠ [] ∧ w <:+: s₁ ∧ w <:+: s₂

/-- **Covered occurrence.** For lists `s₁`, `s₂`, `s` and `w` and a position `k` (positions are
counted from `0`), the occurrence of `w` at position `k` of `s` is covered when another common
subword `v ≠ w` of `s₁` and `s₂` occurs in `s` at a position `j ≤ k` with `k + |w| ≤ j + |v|`:
`v` is a prefix of `s.drop j` (an element of `(s.drop j).inits`), and the positions
`k, …, k + |w| - 1` lie among the positions `j, …, j + |v| - 1` of that occurrence. The definition
does not ask `w` to occur at position `k`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Definition 1 (occurrences covered
by other common subwords). -/
def IsCovered (s₁ s₂ s w : List α) (k : ℕ) : Prop :=
  ∃ j ≤ k, ∃ v ∈ (s.drop j).inits, v ≠ w ∧ k + w.length ≤ j + v.length ∧ IsCommonSubword s₁ s₂ v

/-- **Left-maximal occurrence.** For lists `s₁`, `s₂`, `s` and `w` and a position `k`, the
occurrence of `w` at position `k` of `s` is left-maximal when it cannot be covered from the left:
no common subword `v` of `s₁` and `s₂` occurs in `s` at a position `j < k` and ends where `w` ends,
`j + |v| = k + |w|`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Discovery of the irredundant
common subwords (left-maximal occurrences). -/
def IsLeftMaximal (s₁ s₂ s w : List α) (k : ℕ) : Prop :=
  ¬∃ j < k, ∃ v ∈ (s.drop j).inits, j + v.length = k + w.length ∧ IsCommonSubword s₁ s₂ v

/-- **Right-maximal occurrence.** For lists `s₁`, `s₂`, `s` and `w` and a position `k`, the
occurrence of `w` at position `k` of `s` is right-maximal when it cannot be covered from the right:
no common subword `v` of `s₁` and `s₂` longer than `w` occurs in `s` at the same position `k`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Discovery of the irredundant
common subwords (right-maximal occurrences). -/
def IsRightMaximal (s₁ s₂ s w : List α) (k : ℕ) : Prop :=
  ¬∃ v ∈ (s.drop k).inits, w.length < v.length ∧ IsCommonSubword s₁ s₂ v

/-- **Irredundant common subword.** For lists `s₁` and `s₂` over a type with decidable equality,
a list `w` is an irredundant common subword of `s₁` and `s₂` when it is a common subword and at
least one of its occurrences in `s₁` or in `s₂` is not covered by other common subwords; the
positions of the occurrences of `w` in a list `s` are the elements of `occurrences w s`. A common
subword that is not irredundant is redundant.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Definition 1. -/
def IsIrredundant [DecidableEq α] (s₁ s₂ w : List α) : Prop :=
  IsCommonSubword s₁ s₂ w ∧
    ((∃ k ∈ occurrences w s₁, ¬IsCovered s₁ s₂ s₁ w k) ∨
      ∃ k ∈ occurrences w s₂, ¬IsCovered s₁ s₂ s₂ w k)

section Decidable

variable [DecidableEq α]

/-- **Deciding a common subword.** Over a type with decidable equality, whether a list is a common
subword of `s₁` and `s₂` is decidable.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Definition 1. -/
instance instDecidableIsCommonSubword (s₁ s₂ w : List α) :
    Decidable (IsCommonSubword s₁ s₂ w) := by
  unfold IsCommonSubword
  infer_instance

/-- **Deciding a covered occurrence.** Over a type with decidable equality, whether an occurrence
is covered is decidable: the covering position ranges over `0, …, k` and the covering word over the
prefixes of a suffix of `s`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Definition 1. -/
instance instDecidableIsCovered (s₁ s₂ s w : List α) (k : ℕ) :
    Decidable (IsCovered s₁ s₂ s w k) := by
  unfold IsCovered
  infer_instance

/-- **Deciding a left-maximal occurrence.** Over a type with decidable equality, whether an
occurrence is left-maximal is decidable.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Discovery of the irredundant
common subwords. -/
instance instDecidableIsLeftMaximal (s₁ s₂ s w : List α) (k : ℕ) :
    Decidable (IsLeftMaximal s₁ s₂ s w k) := by
  unfold IsLeftMaximal
  infer_instance

/-- **Deciding a right-maximal occurrence.** Over a type with decidable equality, whether an
occurrence is right-maximal is decidable.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Discovery of the irredundant
common subwords. -/
instance instDecidableIsRightMaximal (s₁ s₂ s w : List α) (k : ℕ) :
    Decidable (IsRightMaximal s₁ s₂ s w k) := by
  unfold IsRightMaximal
  infer_instance

/-- **Deciding an irredundant common subword.** Over a type with decidable equality, whether a list
is an irredundant common subword of `s₁` and `s₂` is decidable.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Definition 1. -/
instance instDecidableIsIrredundant (s₁ s₂ w : List α) :
    Decidable (IsIrredundant s₁ s₂ w) := by
  unfold IsIrredundant
  infer_instance

end Decidable

variable [DecidableEq α]

/-- **Subwords of a list.** The finite set of the infixes of a list `s`, obtained as the prefixes
of its suffixes; it contains the empty word (`mem_subwordFinset`).

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, section Irredundant common
subwords (subwords of a sequence). -/
def subwordFinset (s : List α) : Finset (List α) :=
  (s.tails.flatMap List.inits).toFinset

/-- **The set of irredundant common subwords.** The finite set `I_{s₁, s₂}` of the irredundant
common subwords of `s₁` and `s₂`, taken among the subwords of `s₁` (`mem_irredundantSubwords`).

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Definition 1 and the sentence
after it (the set `I_{s₁, s₂}`). -/
def irredundantSubwords (s₁ s₂ : List α) : Finset (List α) :=
  (subwordFinset s₁).filter (IsIrredundant s₁ s₂)

/-- **Matching statistics.** For lists `s₁` and `s₂` and a position `i`, `matchingStatistic s₁ s₂ i`
is the matching statistic `l_{s₁}(i)` of `s₁` against `s₂`: the largest `l ≤ |s₁| - i` such that
the first `l` letters of `s₁.drop i` form an infix of `s₂`, that is, the length of the longest
subword of `s₁` starting at position `i` that also occurs in `s₂`, and `0` when no such subword is
nonempty. Positions are counted from `0`: the source's `l_{s₁}(i)`, for `1 ≤ i ≤ |s₁|`, is
`matchingStatistic s₁ s₂ (i - 1)`, and the value is `0` for `i ≥ |s₁|`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Background, Matching statistics (the vector
`l` and Table 1). -/
def matchingStatistic (s₁ s₂ : List α) (i : ℕ) : ℕ :=
  Nat.findGreatest (fun l => (s₁.drop i).take l <:+: s₂) (s₁.length - i)

omit [DecidableEq α] in
/-- **Score of a suffix.** For a list `w` and positions `k` and `i`, `suffixScore w k i` is the
score that the vector `l_w` places on position `i` when it is laid on an occurrence of `w` at
position `k`. When `k ≤ i < k + |w|`, position `i` holds the `j`-th letter of the occurrence, for
`j = i - k + 1`, and the score is `l_w[j] = |w| - j + 1 = |w| - (i - k)`, the length of the suffix
of `w` that starts there; at the other positions the score is `0`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, proof of Proposition 1 (the vector
`l_w[j] = |w| - j + 1`, `j = 1, …, |w|`). -/
def suffixScore (w : List α) (k i : ℕ) : ℕ :=
  if k ≤ i ∧ i < k + w.length then w.length - (i - k) else 0

/-- **Superimposed scores.** For a list `s₁`, a finite set `P` of words and a position `i`,
`superimposedScore s₁ P i` lays the vector `l_w` of every `w ∈ P` on every occurrence of `w` in
`s₁` and takes the largest score at position `i`: the maximum of `suffixScore w k i` over `w ∈ P`
and `k ∈ occurrences w s₁`. It is `0` when no such occurrence contains position `i`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, proof of Proposition 1
(superimposing `l_w` on all the occurrences of `w` in `s₁`, maximum score at each position). -/
def superimposedScore (s₁ : List α) (P : Finset (List α)) (i : ℕ) : ℕ :=
  P.sup fun w => (occurrences w s₁).toFinset.sup fun k => suffixScore w k i

/-- **Average common subword score.** The score `ACS(s₁, s₂)` of `s₁` against `s₂`, the mean
`(∑_{i < |s₁|} l_{s₁}(i)) / |s₁|` of the matching statistics of `s₁` against `s₂`; it is `0` when
`s₁` is empty, since division by `0` gives `0`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Background, Matching statistics (the
general form `ACS(s₁, s₂) = (∑_{i=1}^{|s₁|} l[i]) / |s₁|`). -/
noncomputable def averageCommonSubword (s₁ s₂ : List α) : ℝ :=
  (∑ i ∈ Finset.range s₁.length, (matchingStatistic s₁ s₂ i : ℝ)) / s₁.length

/-! ### Common subwords and covered occurrences -/

omit [DecidableEq α] in
/-- **Common subwords of the swapped pair.** A common subword of `s₁` and `s₂` is a common subword
of `s₂` and `s₁`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Definition 1. -/
theorem IsCommonSubword.symm {s₁ s₂ w : List α} (h : IsCommonSubword s₁ s₂ w) :
    IsCommonSubword s₂ s₁ w :=
  ⟨h.1, h.2.2, h.2.1⟩

omit [DecidableEq α] in
/-- **Common subwords do not depend on the order of the strings.** A list is a common subword of
`s₁` and `s₂` if and only if it is a common subword of `s₂` and `s₁`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Definition 1. -/
theorem isCommonSubword_comm {s₁ s₂ w : List α} :
    IsCommonSubword s₁ s₂ w ↔ IsCommonSubword s₂ s₁ w :=
  ⟨IsCommonSubword.symm, IsCommonSubword.symm⟩

omit [DecidableEq α] in
/-- **Nonempty infixes of a common subword.** A nonempty infix `w` of a common subword `v` of `s₁`
and `s₂` is a common subword of `s₁` and `s₂`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Definition 1. -/
theorem IsCommonSubword.of_isInfix {s₁ s₂ v w : List α} (hv : IsCommonSubword s₁ s₂ v)
    (hw : w ≠ []) (hwv : w <:+: v) : IsCommonSubword s₁ s₂ w :=
  ⟨hw, hwv.trans hv.2.1, hwv.trans hv.2.2⟩

omit [DecidableEq α] in
/-- **Covered occurrences do not depend on the order of the strings.** The occurrence of `w` at
position `k` of `s` is covered with respect to `s₁` and `s₂` if and only if it is covered with
respect to `s₂` and `s₁`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Definition 1. -/
theorem isCovered_comm {s₁ s₂ s w : List α} {k : ℕ} :
    IsCovered s₁ s₂ s w k ↔ IsCovered s₂ s₁ s w k := by
  constructor <;>
  · rintro ⟨j, hj, v, hv, hne, hlen, hc⟩
    exact ⟨j, hj, v, hv, hne, hlen, hc.symm⟩

omit [DecidableEq α] in
-- A prefix of a suffix of `s` is an infix of `s`.
private theorem infix_of_prefix_drop {s v : List α} {j : ℕ} (hv : v <+: s.drop j) : v <:+: s :=
  hv.isInfix.trans (List.drop_suffix j s).isInfix

omit [DecidableEq α] in
-- A word occurring at position `j` of `s` has at most `|s| - j` letters.
private theorem length_le_of_prefix_drop {s v : List α} {j : ℕ} (hv : v <+: s.drop j) :
    v.length ≤ s.length - j := by
  simpa using hv.length_le

omit [DecidableEq α] in
-- The suffix of an occurrence at position `j` that starts at position `k ≥ j` occurs at `k`.
private theorem prefix_drop_of_prefix_drop {s v : List α} {j k : ℕ} (hv : v <+: s.drop j)
    (hjk : j ≤ k) : v.drop (k - j) <+: s.drop k := by
  have h := hv.drop (k - j)
  rwa [List.drop_drop, show j + (k - j) = k by omega] at h

omit [DecidableEq α] in
-- Two occurrences in `s`, the first containing the second and not longer, are the same word.
private theorem eq_of_cover {s v w : List α} {j k : ℕ} (hv : v <+: s.drop j)
    (hw : w <+: s.drop k) (hjk : j ≤ k) (hlen : k + w.length ≤ j + v.length)
    (hvw : v.length ≤ w.length) : v = w := by
  have hj : j = k := by omega
  have hl : v.length = w.length := by omega
  subst hj
  rw [List.prefix_iff_eq_take.mp hv, List.prefix_iff_eq_take.mp hw, hl]

omit [DecidableEq α] in
-- An occurrence containing an occurrence of a different word is longer.
private theorem length_lt_of_cover {s v w : List α} {j k : ℕ} (hv : v <+: s.drop j)
    (hw : w <+: s.drop k) (hjk : j ≤ k) (hlen : k + w.length ≤ j + v.length) (hne : v ≠ w) :
    w.length < v.length := by
  by_contra h
  exact hne (eq_of_cover hv hw hjk hlen (by omega))

/-- **Membership in the subwords.** A list `w` belongs to `subwordFinset s` if and only if it is an
infix of `s`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, section Irredundant common
subwords (subwords of a sequence). -/
theorem mem_subwordFinset {s w : List α} : w ∈ subwordFinset s ↔ w <:+: s := by
  simp only [subwordFinset, List.mem_toFinset, List.mem_flatMap, List.mem_tails,
    List.mem_inits]
  constructor
  · rintro ⟨t, ht, hw⟩
    exact hw.isInfix.trans ht.isInfix
  · intro h
    obtain ⟨t, hw, ht⟩ := List.infix_iff_prefix_suffix.mp h
    exact ⟨t, ht, hw⟩

/-- **Membership in the irredundant common subwords.** A list belongs to `irredundantSubwords s₁ s₂`
if and only if it is an irredundant common subword of `s₁` and `s₂`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Definition 1 and the sentence
after it (the set `I_{s₁, s₂}`). -/
theorem mem_irredundantSubwords {s₁ s₂ w : List α} :
    w ∈ irredundantSubwords s₁ s₂ ↔ IsIrredundant s₁ s₂ w := by
  simp only [irredundantSubwords, Finset.mem_filter, mem_subwordFinset]
  exact ⟨fun h => h.2, fun h => ⟨h.1.2.1, h⟩⟩

/-! ### Matching statistics -/

/-- **Matching statistics fit in the string.** The matching statistic of `s₁` against `s₂` at
position `i` is at most `|s₁| - i`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Background, Matching statistics. -/
theorem matchingStatistic_le (s₁ s₂ : List α) (i : ℕ) :
    matchingStatistic s₁ s₂ i ≤ s₁.length - i :=
  Nat.findGreatest_le _

/-- **The longest match occurs in the second string.** The first `l_{s₁}(i)` letters of `s₁.drop i`
form an infix of `s₂`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Background, Matching statistics. -/
theorem take_matchingStatistic_isInfix (s₁ s₂ : List α) (i : ℕ) :
    (s₁.drop i).take (matchingStatistic s₁ s₂ i) <:+: s₂ :=
  Nat.findGreatest_spec (P := fun l => (s₁.drop i).take l <:+: s₂) (Nat.zero_le _)
    (by simp)

/-- **Length of the longest match.** The first `l_{s₁}(i)` letters of `s₁.drop i` form a list of
length `l_{s₁}(i)`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Background, Matching statistics. -/
theorem length_take_matchingStatistic (s₁ s₂ : List α) (i : ℕ) :
    ((s₁.drop i).take (matchingStatistic s₁ s₂ i)).length = matchingStatistic s₁ s₂ i := by
  have := matchingStatistic_le s₁ s₂ i
  simp only [List.length_take, List.length_drop]
  omega

/-- **Characterization of the matching statistics.** A word `v` occurring at position `i` of `s₁`
is an infix of `s₂` if and only if `|v| ≤ l_{s₁}(i)`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Background, Matching statistics (`l[i]`
is the length of the longest subword starting at position `i` of `s₁` that is a subword of `s₂`).
-/
theorem isInfix_iff_length_le_matchingStatistic {s₁ s₂ v : List α} {i : ℕ}
    (hv : v <+: s₁.drop i) : v <:+: s₂ ↔ v.length ≤ matchingStatistic s₁ s₂ i := by
  constructor
  · intro h
    refine Nat.le_findGreatest (length_le_of_prefix_drop hv) ?_
    rwa [← List.prefix_iff_eq_take.mp hv]
  · intro h
    refine List.IsInfix.trans ?_ (take_matchingStatistic_isInfix s₁ s₂ i)
    rw [List.prefix_iff_eq_take.mp hv]
    exact (List.take_isPrefix_take.mpr (Or.inl h)).isInfix

/-! ### Maximal occurrences -/

omit [DecidableEq α] in
/-- **Uncovered occurrences are the left- and right-maximal ones.** For a word `w` occurring at
position `k` of `s`, the occurrence is not covered if and only if it is left-maximal and
right-maximal.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Discovery of the irredundant
common subwords (subwords with an occurrence that is both right- and left-maximal). -/
theorem not_isCovered_iff {s₁ s₂ s w : List α} {k : ℕ} (hw : w <+: s.drop k) :
    ¬IsCovered s₁ s₂ s w k ↔ IsLeftMaximal s₁ s₂ s w k ∧ IsRightMaximal s₁ s₂ s w k := by
  constructor
  · intro hc
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj, v, hv, hlen, hvc⟩
      refine hc ⟨j, hj.le, v, hv, ?_, hlen.ge, hvc⟩
      rintro rfl
      omega
    · rintro ⟨v, hv, hlen, hvc⟩
      refine hc ⟨k, le_rfl, v, hv, ?_, by omega, hvc⟩
      rintro rfl
      exact lt_irrefl _ hlen
  · rintro ⟨hl, hr⟩ ⟨j, hj, v, hv, hne, hlen, hvc⟩
    rw [List.mem_inits] at hv
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · refine hl ⟨j, hj, v.take (k + w.length - j), (List.mem_inits _ _).mpr
        ((List.take_prefix _ _).trans hv), ?_, ?_⟩
      · simp only [List.length_take]
        omega
      · refine hvc.of_isInfix ?_ (List.take_prefix _ _).isInfix
        intro h
        have := congrArg List.length h
        simp only [List.length_take, List.length_nil] at this
        omega
    · exact hr ⟨v, (List.mem_inits _ _).mpr hv, length_lt_of_cover hv hw le_rfl hlen hne, hvc⟩

/-- **Right-maximal occurrences in the first string.** For a common subword `w` of `s₁` and `s₂`
occurring at position `k` of `s₁`, the occurrence is right-maximal if and only if
`|w| = l_{s₁}(k)`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Discovery of the irredundant
common subwords (right-maximal occurrences and the lengths `l_{s₁}(i)`). -/
theorem isRightMaximal_iff {s₁ s₂ w : List α} {k : ℕ} (hw : IsCommonSubword s₁ s₂ w)
    (hk : w <+: s₁.drop k) :
    IsRightMaximal s₁ s₂ s₁ w k ↔ w.length = matchingStatistic s₁ s₂ k := by
  have hle : w.length ≤ matchingStatistic s₁ s₂ k :=
    (isInfix_iff_length_le_matchingStatistic hk).mp hw.2.2
  constructor
  · intro hr
    by_contra hne
    refine hr ⟨(s₁.drop k).take (matchingStatistic s₁ s₂ k),
      (List.mem_inits _ _).mpr (List.take_prefix _ _), ?_, ?_⟩
    · rw [length_take_matchingStatistic]
      omega
    · refine ⟨?_, (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix,
        take_matchingStatistic_isInfix s₁ s₂ k⟩
      intro h
      have := length_take_matchingStatistic s₁ s₂ k
      rw [h, List.length_nil] at this
      omega
  · rintro heq ⟨v, hv, hlen, hvc⟩
    rw [List.mem_inits] at hv
    have := (isInfix_iff_length_le_matchingStatistic hv).mp hvc.2.2
    omega

/-- **Left-maximal occurrences in the first string.** For every list `w` and position `k`, the
occurrence of `w` at position `k` of `s₁` is left-maximal (`IsLeftMaximal`, which does not ask `w`
to occur there) if and only if `k = 0` or `l_{s₁}(k - 1) ≤ |w|`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Discovery of the irredundant
common subwords (occurrences that cannot be covered by a subword appearing at position `i - 1`). -/
theorem isLeftMaximal_iff {s₁ s₂ w : List α} {k : ℕ} :
    IsLeftMaximal s₁ s₂ s₁ w k ↔ k = 0 ∨ matchingStatistic s₁ s₂ (k - 1) ≤ w.length := by
  constructor
  · intro hl
    by_contra h
    push Not at h
    obtain ⟨hk, hlt⟩ := h
    have hM := matchingStatistic_le s₁ s₂ (k - 1)
    refine hl ⟨k - 1, by omega, (s₁.drop (k - 1)).take (w.length + 1),
      (List.mem_inits _ _).mpr (List.take_prefix _ _), ?_, ?_⟩
    · simp only [List.length_take, List.length_drop]
      omega
    · refine ⟨?_, (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix, ?_⟩
      · intro h
        have := congrArg List.length h
        simp only [List.length_take, List.length_drop, List.length_nil] at this
        omega
      · refine (isInfix_iff_length_le_matchingStatistic (List.take_prefix _ _)).mpr ?_
        simp only [List.length_take, List.length_drop]
        omega
  · rintro h ⟨j, hj, v, hv, hlen, hvc⟩
    rw [List.mem_inits] at hv
    have hu : v.drop (k - 1 - j) <+: s₁.drop (k - 1) :=
      prefix_drop_of_prefix_drop hv (k := k - 1) (by omega)
    have hinf : v.drop (k - 1 - j) <:+: s₂ := (List.drop_suffix _ _).isInfix.trans hvc.2.2
    have := (isInfix_iff_length_le_matchingStatistic hu).mp hinf
    simp only [List.length_drop] at this
    omega

/-- **An uncovered occurrence in the first string is a longest match.** If a common subword `w` of
`s₁` and `s₂` occurs at position `k` of `s₁` and this occurrence is not covered, then
`|w| = l_{s₁}(k)`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, proof of Proposition 1 (at an
occurrence `i` that is not covered, `l_{s₁}(i)` corresponds exactly to `|w|`). -/
theorem length_eq_matchingStatistic_of_not_isCovered {s₁ s₂ w : List α} {k : ℕ}
    (hw : IsCommonSubword s₁ s₂ w) (hk : MatchAt w s₁ k) (hc : ¬IsCovered s₁ s₂ s₁ w k) :
    w.length = matchingStatistic s₁ s₂ k :=
  (isRightMaximal_iff hw hk.2).mp ((not_isCovered_iff hk.2).mp hc).2

/-- **The word at an uncovered occurrence in the first string.** If a common subword `w` of `s₁`
and `s₂` occurs at position `k` of `s₁` and this occurrence is not covered, then `w` is the
longest match `(s₁.drop k).take (l_{s₁}(k))`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, proof of Proposition 1. -/
theorem eq_take_matchingStatistic_of_not_isCovered {s₁ s₂ w : List α} {k : ℕ}
    (hw : IsCommonSubword s₁ s₂ w) (hk : MatchAt w s₁ k) (hc : ¬IsCovered s₁ s₂ s₁ w k) :
    w = (s₁.drop k).take (matchingStatistic s₁ s₂ k) := by
  rw [← length_eq_matchingStatistic_of_not_isCovered hw hk hc]
  exact List.prefix_iff_eq_take.mp hk.2

/-- **Positions of uncovered occurrences in the first string.** Position `k` of `s₁` holds an
occurrence of some common subword of `s₁` and `s₂` that is not covered if and only if
`0 < l_{s₁}(k)` and either `k = 0` or `l_{s₁}(k - 1) ≤ l_{s₁}(k)`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Discovery of the irredundant
common subwords (occurrences `i` whose length is greater than or equal to the length stored at
`i - 1`). -/
theorem exists_not_isCovered_iff {s₁ s₂ : List α} {k : ℕ} :
    (∃ w, IsCommonSubword s₁ s₂ w ∧ k ∈ occurrences w s₁ ∧ ¬IsCovered s₁ s₂ s₁ w k) ↔
      0 < matchingStatistic s₁ s₂ k ∧
        (k = 0 ∨ matchingStatistic s₁ s₂ (k - 1) ≤ matchingStatistic s₁ s₂ k) := by
  constructor
  · rintro ⟨w, hw, hk, hc⟩
    rw [mem_occurrences_iff] at hk
    have hlen := length_eq_matchingStatistic_of_not_isCovered hw hk hc
    have hl := ((not_isCovered_iff hk.2).mp hc).1
    rw [isLeftMaximal_iff, hlen] at hl
    refine ⟨?_, hl⟩
    rw [← hlen]
    exact List.length_pos_iff.mpr hw.1
  · rintro ⟨hpos, hl⟩
    have hM := matchingStatistic_le s₁ s₂ k
    have hlen := length_take_matchingStatistic s₁ s₂ k
    set w := (s₁.drop k).take (matchingStatistic s₁ s₂ k) with hwdef
    have hw : IsCommonSubword s₁ s₂ w := by
      refine ⟨?_, (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix,
        take_matchingStatistic_isInfix s₁ s₂ k⟩
      intro h
      rw [h, List.length_nil] at hlen
      omega
    have hk : MatchAt w s₁ k := ⟨by omega, List.take_prefix _ _⟩
    refine ⟨w, hw, (mem_occurrences_iff _ _ _).mpr hk, (not_isCovered_iff hk.2).mpr ⟨?_, ?_⟩⟩
    · rw [isLeftMaximal_iff, hlen]
      exact hl
    · exact (isRightMaximal_iff hw hk.2).mpr hlen

/-- **Irredundant common subwords by maximal occurrences.** A list `w` is an irredundant common
subword of `s₁` and `s₂` if and only if it is a common subword with an occurrence in `s₁` or in
`s₂` that is both left-maximal and right-maximal.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Discovery of the irredundant
common subwords (the subwords with an occurrence that is both right- and left-maximal are the
irredundant common subwords). -/
theorem isIrredundant_iff {s₁ s₂ w : List α} :
    IsIrredundant s₁ s₂ w ↔ IsCommonSubword s₁ s₂ w ∧
      ((∃ k ∈ occurrences w s₁, IsLeftMaximal s₁ s₂ s₁ w k ∧ IsRightMaximal s₁ s₂ s₁ w k) ∨
        ∃ k ∈ occurrences w s₂, IsLeftMaximal s₁ s₂ s₂ w k ∧ IsRightMaximal s₁ s₂ s₂ w k) := by
  unfold IsIrredundant
  constructor
  · rintro ⟨hw, ⟨k, hk, hc⟩ | ⟨k, hk, hc⟩⟩
    · exact ⟨hw, Or.inl ⟨k, hk,
        (not_isCovered_iff ((mem_occurrences_iff _ _ _).mp hk).2).mp hc⟩⟩
    · exact ⟨hw, Or.inr ⟨k, hk,
        (not_isCovered_iff ((mem_occurrences_iff _ _ _).mp hk).2).mp hc⟩⟩
  · rintro ⟨hw, ⟨k, hk, hc⟩ | ⟨k, hk, hc⟩⟩
    · exact ⟨hw, Or.inl ⟨k, hk,
        (not_isCovered_iff ((mem_occurrences_iff _ _ _).mp hk).2).mpr hc⟩⟩
    · exact ⟨hw, Or.inr ⟨k, hk,
        (not_isCovered_iff ((mem_occurrences_iff _ _ _).mp hk).2).mpr hc⟩⟩

/-- **Irredundant common subwords do not depend on the order of the strings.** A list is an
irredundant common subword of `s₁` and `s₂` if and only if it is one of `s₂` and `s₁`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Definition 1. -/
theorem isIrredundant_comm {s₁ s₂ w : List α} :
    IsIrredundant s₁ s₂ w ↔ IsIrredundant s₂ s₁ w := by
  unfold IsIrredundant
  simp only [@isCovered_comm _ s₁ s₂]
  constructor
  · rintro ⟨hw, h | h⟩
    · exact ⟨hw.symm, Or.inr h⟩
    · exact ⟨hw.symm, Or.inl h⟩
  · rintro ⟨hw, h | h⟩
    · exact ⟨hw.symm, Or.inr h⟩
    · exact ⟨hw.symm, Or.inl h⟩

/-- **The set of irredundant common subwords does not depend on the order of the strings.**
`I_{s₁, s₂} = I_{s₂, s₁}`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Definition 1. -/
theorem irredundantSubwords_comm (s₁ s₂ : List α) :
    irredundantSubwords s₁ s₂ = irredundantSubwords s₂ s₁ := by
  ext w
  rw [mem_irredundantSubwords, mem_irredundantSubwords, isIrredundant_comm]

/-! ### Covering by irredundant common subwords -/

-- Induction on `|s| - |w|`: a covered occurrence is covered by a longer common subword.
private theorem exists_irredundant_cover_aux {s₁ s₂ s : List α} (hs : s = s₁ ∨ s = s₂) :
    ∀ n : ℕ, ∀ w : List α, ∀ k : ℕ, s.length - w.length < n → IsCommonSubword s₁ s₂ w →
      MatchAt w s k → ∃ v ∈ irredundantSubwords s₁ s₂, ∃ j ≤ k, MatchAt v s j ∧
        k + w.length ≤ j + v.length
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, w, k, hn, hw, hk => by
    by_cases hc : IsCovered s₁ s₂ s w k
    · obtain ⟨j, hjk, v, hv, hne, hlen, hvc⟩ := hc
      rw [List.mem_inits] at hv
      have hwv := length_lt_of_cover hv hk.2 hjk hlen hne
      have hvs := length_le_of_prefix_drop hv
      obtain ⟨u, hu, i, hij, hui, hlen'⟩ :=
        exists_irredundant_cover_aux hs n v j (by omega) hvc ⟨by have := hk.1; omega, hv⟩
      exact ⟨u, hu, i, by omega, hui, by omega⟩
    · refine ⟨w, mem_irredundantSubwords.mpr ⟨hw, ?_⟩, k, le_rfl, hk, le_rfl⟩
      rcases hs with rfl | rfl
      · exact Or.inl ⟨k, (mem_occurrences_iff _ _ _).mpr hk, hc⟩
      · exact Or.inr ⟨k, (mem_occurrences_iff _ _ _).mpr hk, hc⟩

/-- **Every occurrence of a common subword lies inside an irredundant one.** Let `s` be `s₁` or
`s₂`. For every common subword `w` of `s₁` and `s₂` occurring at position `k` of `s`, some
irredundant common subword `v` occurs in `s` at a position `j ≤ k` with `k + |w| ≤ j + |v|`
(possibly `v = w` and `j = k`).

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, proof of Proposition 1 (every
occurrence of a common subword is covered by some occurrence of a subword in `I_{s₁, s₂}`). -/
theorem exists_irredundant_cover {s₁ s₂ s w : List α} {k : ℕ} (hs : s = s₁ ∨ s = s₂)
    (hw : IsCommonSubword s₁ s₂ w) (hk : MatchAt w s k) :
    ∃ v ∈ irredundantSubwords s₁ s₂, ∃ j ≤ k, MatchAt v s j ∧ k + w.length ≤ j + v.length :=
  exists_irredundant_cover_aux hs _ w k (Nat.lt_succ_self _) hw hk

/-! ### The number of irredundant common subwords -/

/-- **Irredundant common subwords are longest matches.** Every irredundant common subword of `s₁`
and `s₂` is `(s₁.drop k).take (l_{s₁}(k))` for some position `k < |s₁|`, or
`(s₂.drop k).take (l_{s₂}(k))` for some position `k < |s₂|`, where `l_{s₂}` denotes the matching
statistics of `s₂` against `s₁`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, section Irredundant common
subwords (the bound `m + n`) and Discovery of the irredundant common subwords. -/
theorem irredundantSubwords_subset (s₁ s₂ : List α) :
    irredundantSubwords s₁ s₂ ⊆
      (Finset.range s₁.length).image (fun k => (s₁.drop k).take (matchingStatistic s₁ s₂ k)) ∪
        (Finset.range s₂.length).image
          (fun k => (s₂.drop k).take (matchingStatistic s₂ s₁ k)) := by
  intro w hw
  rw [mem_irredundantSubwords] at hw
  obtain ⟨hwc, ⟨k, hk, hc⟩ | ⟨k, hk, hc⟩⟩ := hw
  · rw [mem_occurrences_iff] at hk
    have hpos := List.length_pos_iff.mpr hwc.1
    have := length_le_of_prefix_drop hk.2
    refine Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩)
    exact (eq_take_matchingStatistic_of_not_isCovered hwc hk hc).symm
  · rw [mem_occurrences_iff] at hk
    have hpos := List.length_pos_iff.mpr hwc.1
    have := length_le_of_prefix_drop hk.2
    refine Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩)
    exact (eq_take_matchingStatistic_of_not_isCovered hwc.symm hk
      (isCovered_comm.not.mp hc)).symm

/-- **Linear size of the irredundant common subwords.** The set `I_{s₁, s₂}` of the irredundant
common subwords of `s₁` and `s₂` has at most `|s₁| + |s₂|` elements.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, section Irredundant common
subwords (the number of irredundant common subwords is bounded by `m + n`). -/
theorem card_irredundantSubwords_le (s₁ s₂ : List α) :
    (irredundantSubwords s₁ s₂).card ≤ s₁.length + s₂.length := by
  refine (Finset.card_le_card (irredundantSubwords_subset s₁ s₂)).trans ?_
  refine (Finset.card_union_le _ _).trans ?_
  gcongr
  · exact Finset.card_image_le.trans (Finset.card_range _).le
  · exact Finset.card_image_le.trans (Finset.card_range _).le

/-! ### Matching statistics from irredundant common subwords -/

/-- **Superimposed common subwords never exceed the matching statistics.** For a finite set `P` of
common subwords of `s₁` and `s₂`, the superimposed score at every position `i` is at most
`l_{s₁}(i)`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, proof of Proposition 1. -/
theorem superimposedScore_le_matchingStatistic {s₁ s₂ : List α} {P : Finset (List α)}
    (hP : ∀ w ∈ P, IsCommonSubword s₁ s₂ w) (i : ℕ) :
    superimposedScore s₁ P i ≤ matchingStatistic s₁ s₂ i := by
  unfold superimposedScore
  refine Finset.sup_le fun w hw => Finset.sup_le fun k hk => ?_
  rw [List.mem_toFinset, mem_occurrences_iff] at hk
  unfold suffixScore
  split_ifs with h
  · have h1 := prefix_drop_of_prefix_drop hk.2 h.1
    have h2 : w.drop (i - k) <:+: s₂ := (List.drop_suffix _ _).isInfix.trans (hP w hw).2.2
    simpa using (isInfix_iff_length_le_matchingStatistic h1).mp h2
  · exact Nat.zero_le _

/-- **Superimposed scores grow with the set of words.** If `P ⊆ Q`, then the superimposed score of
`P` at every position is at most that of `Q`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, proof of Proposition 1. -/
theorem superimposedScore_mono {s₁ : List α} {P Q : Finset (List α)} (h : P ⊆ Q) (i : ℕ) :
    superimposedScore s₁ P i ≤ superimposedScore s₁ Q i :=
  Finset.sup_mono h

/-- **Proposition 1: matching statistics from the irredundant common subwords.** At every position
`i`, the matching statistic `l_{s₁}(i)` of `s₁` against `s₂` equals the largest score
`|w| - (i - k)` over the irredundant common subwords `w` of `s₁` and `s₂` and the positions `k` of
their occurrences in `s₁` with `k ≤ i < k + |w|`, and `0` when there is no such pair.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Proposition 1 and its proof. -/
theorem matchingStatistic_eq_superimposedScore (s₁ s₂ : List α) (i : ℕ) :
    matchingStatistic s₁ s₂ i = superimposedScore s₁ (irredundantSubwords s₁ s₂) i := by
  refine le_antisymm ?_ (superimposedScore_le_matchingStatistic
    (fun w hw => (mem_irredundantSubwords.mp hw).1) i)
  rcases Nat.eq_zero_or_pos (matchingStatistic s₁ s₂ i) with h0 | hpos
  · rw [h0]
    exact Nat.zero_le _
  have hM := matchingStatistic_le s₁ s₂ i
  have hlen := length_take_matchingStatistic s₁ s₂ i
  set u := (s₁.drop i).take (matchingStatistic s₁ s₂ i) with hudef
  have hu : IsCommonSubword s₁ s₂ u := by
    refine ⟨?_, (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix,
      take_matchingStatistic_isInfix s₁ s₂ i⟩
    intro h
    rw [h, List.length_nil] at hlen
    omega
  obtain ⟨v, hv, j, hji, hvj, hcov⟩ :=
    exists_irredundant_cover (Or.inl rfl) hu (⟨by omega, List.take_prefix _ _⟩ : MatchAt u s₁ i)
  unfold superimposedScore
  refine le_trans ?_ (Finset.le_sup (f := fun w => (occurrences w s₁).toFinset.sup
    fun k => suffixScore w k i) hv)
  refine le_trans ?_ (Finset.le_sup (f := fun k => suffixScore v k i)
    (List.mem_toFinset.mpr ((mem_occurrences_iff _ _ _).mpr hvj)))
  have hspan : j ≤ i ∧ i < j + v.length := ⟨hji, by omega⟩
  simp only [suffixScore, hspan, and_self, ↓reduceIte]
  omega

/-- **Redundant common subwords add nothing.** For every finite set `P` of common subwords of `s₁`
and `s₂` that contains all irredundant common subwords, the superimposed score of `P` at every
position `i` is `l_{s₁}(i)`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Proposition 1. -/
theorem superimposedScore_eq_of_subset {s₁ s₂ : List α} {P : Finset (List α)}
    (hP : ∀ w ∈ P, IsCommonSubword s₁ s₂ w) (hI : irredundantSubwords s₁ s₂ ⊆ P) (i : ℕ) :
    superimposedScore s₁ P i = matchingStatistic s₁ s₂ i :=
  le_antisymm (superimposedScore_le_matchingStatistic hP i)
    ((matchingStatistic_eq_superimposedScore s₁ s₂ i).trans_le (superimposedScore_mono hI i))

/-- **An uncovered occurrence in the first string cannot be omitted.** Let `w` be a common subword
of `s₁` and `s₂` with an occurrence at position `k` of `s₁` that is not covered. Then every finite
set `P` of common subwords of `s₁` and `s₂` with `w ∉ P` has superimposed score at position `k`
less than `l_{s₁}(k)`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, proof of Proposition 1 (the
subword `w` is necessary to compute the matching statistics). -/
theorem superimposedScore_lt_matchingStatistic {s₁ s₂ w : List α} {k : ℕ}
    {P : Finset (List α)} (hP : ∀ v ∈ P, IsCommonSubword s₁ s₂ v) (hwP : w ∉ P)
    (hw : IsCommonSubword s₁ s₂ w) (hk : k ∈ occurrences w s₁)
    (hc : ¬IsCovered s₁ s₂ s₁ w k) :
    superimposedScore s₁ P k < matchingStatistic s₁ s₂ k := by
  rw [mem_occurrences_iff] at hk
  have hpos := List.length_pos_iff.mpr hw.1
  rw [← length_eq_matchingStatistic_of_not_isCovered hw hk hc]
  unfold superimposedScore
  refine (Finset.sup_lt_iff (by simpa using hpos)).mpr fun v hv =>
    (Finset.sup_lt_iff (by simpa using hpos)).mpr fun j hj => ?_
  rw [List.mem_toFinset, mem_occurrences_iff] at hj
  unfold suffixScore
  split_ifs with h
  · by_contra hge
    exact hc ⟨j, h.1, v, (List.mem_inits _ _).mpr hj.2, fun hvw => hwP (hvw ▸ hv), by omega,
      hP v hv⟩
  · exact hpos

/-- **Proposition 1: irredundant common subwords that cannot be omitted.** If a common subword `w`
of `s₁` and `s₂` has an occurrence at position `k` of `s₁` that is not covered, then
`w ∈ I_{s₁, s₂}`, and superimposing the other irredundant common subwords gives a score less than
`l_{s₁}(k)` at position `k`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Proposition 1 and its proof. -/
theorem superimposedScore_erase_lt_matchingStatistic {s₁ s₂ w : List α} {k : ℕ}
    (hw : IsCommonSubword s₁ s₂ w) (hk : k ∈ occurrences w s₁)
    (hc : ¬IsCovered s₁ s₂ s₁ w k) :
    w ∈ irredundantSubwords s₁ s₂ ∧
      superimposedScore s₁ ((irredundantSubwords s₁ s₂).erase w) k <
        matchingStatistic s₁ s₂ k :=
  ⟨mem_irredundantSubwords.mpr ⟨hw, Or.inl ⟨k, hk, hc⟩⟩,
    superimposedScore_lt_matchingStatistic
      (fun _ hv => (mem_irredundantSubwords.mp (Finset.mem_of_mem_erase hv)).1)
      (Finset.notMem_erase w _) hw hk hc⟩

/-! ### The average common subword score -/

/-- **The average common subword score from the irredundant common subwords.** `ACS(s₁, s₂)` is
the mean over the positions `i < |s₁|` of the superimposed scores of the irredundant common
subwords of `s₁` and `s₂`.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012) 34, Background, Matching statistics (the
average common subword score), and Methods, Proposition 1. -/
theorem averageCommonSubword_eq (s₁ s₂ : List α) :
    averageCommonSubword s₁ s₂ = (∑ i ∈ Finset.range s₁.length,
      (superimposedScore s₁ (irredundantSubwords s₁ s₂) i : ℝ)) / s₁.length := by
  simp only [averageCommonSubword, matchingStatistic_eq_superimposedScore]

end Domains.Biology.ComputationalBiology.IrredundantCommonSubwords
