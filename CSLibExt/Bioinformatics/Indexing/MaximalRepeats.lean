/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.RadixTrie
public import CSLibExt.Algorithms.Lean.DataStructures.SuffixTree
public import CSLibExt.Algorithms.Lean.StringMatching.Basic
public import CSLibExt.Bioinformatics.Indexing.MinimalAbsentWords
public import CSLibExt.Bioinformatics.Indexing.SuffixArrayBWT
public import Mathlib.Data.Set.Card
import Mathlib.Data.List.GetD

/-!
# Maximal repeats and minimal absent words

Let `S` be a finite string over an alphabet `σ`. Positions are zero-based: a word `α` occurs at
`p` when `p ≤ |S|` and `α` is a prefix of `S` with its first `p` letters removed
(`StringMatching.MatchAt`), so the empty word occurs at each of `0, …, |S|`. The left character of
an occurrence at `p` is `S[p - 1]`, or a virtual start character `#` when `p = 0`; its right
character is `S[p + |α|]`, or a virtual end character `†` when the occurrence ends `S`. Both
virtual characters lie outside `σ` and are written `none`; a left character is only ever compared
with a left character, and a right one with a right one. A maximal repeated pair is a pair of
distinct occurrences of one word whose left characters differ and whose right characters differ,
and a maximal repeat is a word with such a pair.

Following Pinho, Ferreira, Garcia and Rodrigues, a minimal absent word is a word `γ` with
`|γ| ≥ 3` that does not occur in `S` while `γ` without its first letter and `γ` without its last
letter do. For words of length at least two that is `MinimalAbsentWords.IsMinimalAbsent`, so here
a minimal absent word is a word of length at least three satisfying it.

## Main results

* `isMaximalRepeat_of_isMinimalAbsent` (Theorem 1): if `lαr`, with letters `l` and `r`, satisfies
  `IsMinimalAbsent`, then `α` is a maximal repeat.
* `isMinimalAbsent_iff_not_mem_enclosingPairs` (Theorem 2): for letters `l` left of an occurrence
  of `α` and `r` right of one, `lαr` satisfies `IsMinimalAbsent` exactly when the pair `(l, r)`
  encloses no occurrence of `α`. For minimal absent words of length at least three `α` must be
  nonempty, as `nil_middle_counterexample` shows with `S = ab`.
* `encard_isMaximalRepeat_le` and `encard_isMinimalAbsent_le`: `S` has at most `|S|` maximal
  repeats, and over a finite alphabet at most `|S| |σ|²` minimal absent words.
* `isLeftDiverseInternalLabel_iff`: the maximal repeats are the path labels of the left-diverse
  internal nodes of the suffix tree of `S`; `isMaximalRepeat_nil`: the empty word, the label of the
  root, is a maximal repeat of every nonempty `S`.
* `isMaximalRepeat_iff_suffixArray` and `enclosing_iff_suffixArray`, over a linearly ordered
  alphabet: the maximal repeats, and the characters around the occurrences of a word, read off the
  suffix array of `S` with a sentinel appended, its LCP array and the Burrows–Wheeler transform.
* `isMinimalAbsent_iff_exists_isMaximalRepeat`: the minimal absent words are the words `lαr` with
  `α` a nonempty maximal repeat and `(l, r)` a pair of letters that Theorem 2 accepts.
* `minimalAbsentWords_maximalRepeats`: all of these together, over a finite linearly ordered
  alphabet.

The bound on maximal repeats sends each of them to its last occurrence whose right character
differs from that of its very last occurrence, which is one-to-one into `{0, …, |S| - 1}`. No
running time is claimed for finding maximal repeats or minimal absent words.

## References

* A. J. Pinho, P. J. S. G. Ferreira, S. P. Garcia and J. M. O. S. Rodrigues, *On finding minimal
  absent words*, BMC Bioinformatics 10 (2009), 137, Definitions 1–6, Theorems 1–2 and the
  subsections "Suffix trees" and "Suffix arrays", <https://doi.org/10.1186/1471-2105-10-137>.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Indexing.MaximalRepeats

open Cslib.Algorithms.Lean.StringMatching
open MinimalAbsentWords (IsMinimalAbsent isMinimalAbsent_cons_append_iff isMinimalAbsent_iff)

variable {σ : Type*}

/-! ### Characters around an occurrence -/

-- The character left of the zero-based position `p` of `S`: `S[p - 1]`, or `none`, which stands
-- for the virtual start character `#`, at `p = 0`.
def leftChar (S : List σ) : ℕ → Option σ
  | 0 => none
  | p + 1 => S[p]?

-- The character right of an occurrence of `α` at the zero-based position `p` of `S`:
-- `S[p + |α|]`, or `none`, which stands for the virtual end character `†`, when the occurrence
-- ends the string.
def rightChar (S α : List σ) (p : ℕ) : Option σ :=
  S[p + α.length]?

@[simp] theorem leftChar_zero (S : List σ) : leftChar S 0 = none := rfl

@[simp] theorem leftChar_succ (S : List σ) (p : ℕ) : leftChar S (p + 1) = S[p]? := rfl

-- A word followed by a letter is a prefix exactly when the word is and the letter comes next.
private theorem append_singleton_prefix_iff {α L : List σ} {r : σ} :
    α ++ [r] <+: L ↔ α <+: L ∧ L[α.length]? = some r := by
  constructor
  · intro h
    refine ⟨(List.prefix_append α [r]).trans h, ?_⟩
    simpa using (List.prefix_iff_getElem?.mp h) α.length (by simp)
  · rintro ⟨⟨t, rfl⟩, ht⟩
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at ht
    obtain _ | ⟨c, t⟩ := t
    · simp at ht
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
      subst ht
      exact ⟨t, by simp⟩

-- `l :: α` occurs at `p` exactly when `α` occurs at `p + 1` with `l` on its left.
theorem matchAt_cons_iff {S α : List σ} {l : σ} {p : ℕ} :
    MatchAt (l :: α) S p ↔ MatchAt α S (p + 1) ∧ leftChar S (p + 1) = some l := by
  rw [matchAt_iff, matchAt_iff, leftChar_succ]
  by_cases hp : p < S.length
  · rw [List.drop_eq_getElem_cons hp, List.cons_prefix_cons, List.getElem?_eq_getElem hp,
      Option.some.injEq]
    constructor
    · rintro ⟨-, rfl, h⟩
      exact ⟨⟨hp, h⟩, rfl⟩
    · rintro ⟨⟨-, h⟩, rfl⟩
      exact ⟨hp.le, rfl, h⟩
  · rw [List.getElem?_eq_none (by omega), List.drop_eq_nil_of_le (by omega)]
    simp

-- `α ++ [r]` occurs at `p` exactly when `α` occurs at `p` with `r` on its right.
theorem matchAt_append_singleton_iff {S α : List σ} {r : σ} {p : ℕ} :
    MatchAt (α ++ [r]) S p ↔ MatchAt α S p ∧ rightChar S α p = some r := by
  rw [matchAt_iff, matchAt_iff, append_singleton_prefix_iff, rightChar, List.getElem?_drop]
  tauto

-- `l :: (α ++ [r])` occurs at `p` exactly when `α` occurs at `p + 1` enclosed by `l` and `r`.
theorem matchAt_cons_append_singleton_iff {S α : List σ} {l r : σ} {p : ℕ} :
    MatchAt (l :: (α ++ [r])) S p ↔
      MatchAt α S (p + 1) ∧ leftChar S (p + 1) = some l ∧ rightChar S α (p + 1) = some r := by
  rw [matchAt_cons_iff, matchAt_append_singleton_iff]
  constructor
  · rintro ⟨⟨h, hr⟩, hl⟩
    exact ⟨h, hl, hr⟩
  · rintro ⟨h, hl, hr⟩
    exact ⟨⟨h, hr⟩, hl⟩

-- An occurrence of `β` at `p` reads `β` from position `p` on.
private theorem getElem?_add_of_matchAt {S β : List σ} {p i : ℕ} (h : MatchAt β S p)
    (hi : i < β.length) : S[p + i]? = β[i]? := by
  rw [← List.getElem?_drop, List.getElem?_eq_getElem hi]
  exact (List.prefix_iff_getElem?.mp h.2) i hi

/-! ### Maximal repeats -/

/-- **Maximal repeated pair of a string.** For a finite string `S` over an alphabet `σ`, a word
`α` and zero-based positions `p₁` and `p₂`, the triple `(p₁, p₂, α)` is a maximal repeated pair
of `S` when `p₁ ≠ p₂`, both are occurrences of `α` (each is at most `|S|` and `α` is a prefix of
`S` with that many first letters removed), the characters left of the two occurrences differ, and
so do the characters right of them. The character left of position `p` is `S[p - 1]`, or a
virtual start character `#` outside `σ` when `p = 0`; the character right of an occurrence at `p`
is `S[p + |α|]`, or a virtual end character `†` outside `σ` when `p + |α| = |S|`.

Source: A. J. Pinho, P. J. S. G. Ferreira, S. P. Garcia and J. M. O. S. Rodrigues, *On finding
minimal absent words*, BMC Bioinformatics 10 (2009), 137, Definition 1. -/
def IsMaximalRepeatedPair (S : List σ) (p₁ p₂ : ℕ) (α : List σ) : Prop :=
  p₁ ≠ p₂ ∧ MatchAt α S p₁ ∧ MatchAt α S p₂ ∧ leftChar S p₁ ≠ leftChar S p₂ ∧
    rightChar S α p₁ ≠ rightChar S α p₂

/-- **Maximal repeat of a string.** For a finite string `S` over an alphabet `σ`, a word `α` is a
maximal repeat of `S` when some pair of zero-based positions `p₁`, `p₂` makes `(p₁, p₂, α)` a
maximal repeated pair of `S`: two distinct occurrences of `α` whose left characters differ and
whose right characters differ, where the left character of the occurrence at position `0` is a
virtual start character `#` and the right character of an occurrence that ends `S` is a virtual
end character `†`, both outside `σ`.

Source: A. J. Pinho, P. J. S. G. Ferreira, S. P. Garcia and J. M. O. S. Rodrigues, *On finding
minimal absent words*, BMC Bioinformatics 10 (2009), 137, Definition 2. -/
def IsMaximalRepeat (S α : List σ) : Prop :=
  ∃ p₁ p₂, IsMaximalRepeatedPair S p₁ p₂ α

section Decidable

variable [DecidableEq σ]

instance decidableIsMaximalRepeatedPair (S : List σ) (p₁ p₂ : ℕ) (α : List σ) :
    Decidable (IsMaximalRepeatedPair S p₁ p₂ α) := by
  unfold IsMaximalRepeatedPair
  infer_instance

instance decidableIsMaximalRepeat (S α : List σ) : Decidable (IsMaximalRepeat S α) :=
  decidable_of_iff
    (∃ p₁ ∈ occurrences α S, ∃ p₂ ∈ occurrences α S, IsMaximalRepeatedPair S p₁ p₂ α) <| by
    simp only [mem_occurrences_iff, IsMaximalRepeat]
    constructor
    · rintro ⟨p₁, -, p₂, -, h⟩
      exact ⟨p₁, p₂, h⟩
    · rintro ⟨p₁, p₂, h⟩
      exact ⟨p₁, h.2.1, p₂, h.2.2.1, h⟩

end Decidable

/-! ### Enclosing characters -/

section Enclosing

variable [DecidableEq σ]

/-- **Left characters of a word in a string.** For a finite string `S` over an alphabet `σ` with
decidable equality and a word `α`, the left characters of `α` form the finite set of the characters
`S[p - 1]` over the zero-based occurrences `p` of `α` in `S` (the positions `p ≤ |S|` at which `α`
is a prefix of `S` with its first `p` letters removed), where `S[p - 1]` is a virtual start
character `#` (here `none`) when `p = 0`.

Source: A. J. Pinho, P. J. S. G. Ferreira, S. P. Garcia and J. M. O. S. Rodrigues, *On finding
minimal absent words*, BMC Bioinformatics 10 (2009), 137, subsection "Basic definitions", the set of
characters to the immediate left of the occurrences of `α`. -/
def leftChars (S α : List σ) : Finset (Option σ) :=
  ((occurrences α S).map (leftChar S)).toFinset

/-- **Right characters of a word in a string.** For a finite string `S` over an alphabet `σ` with
decidable equality and a word `α`, the right characters of `α` form the finite set of the
characters `S[p + |α|]` over the zero-based occurrences `p` of `α` in `S` (the positions `p ≤ |S|`
at which `α` is a prefix of `S` with its first `p` letters removed), where `S[p + |α|]` is a
virtual end character `†` (here `none`) when `p + |α| = |S|`.

Source: A. J. Pinho, P. J. S. G. Ferreira, S. P. Garcia and J. M. O. S. Rodrigues, *On finding
minimal absent words*, BMC Bioinformatics 10 (2009), 137, subsection "Basic definitions", the set of
characters to the immediate right of the occurrences of `α`. -/
def rightChars (S α : List σ) : Finset (Option σ) :=
  ((occurrences α S).map (rightChar S α)).toFinset

/-- **Enclosing character pairs of a word in a string.** For a finite string `S` over an alphabet
`σ` with decidable equality and a word `α`, the enclosing pairs of `α` form the finite set of
pairs `(S[p - 1], S[p + |α|])` over the zero-based occurrences `p` of `α` in `S` (the positions
`p ≤ |S|` at which `α` is a prefix of `S` with its first `p` letters removed), where `S[p - 1]` is
a virtual start character `#` (here `none`) when `p = 0` and `S[p + |α|]` is a virtual end
character `†` (here `none`) when `p + |α| = |S|`.

Source: A. J. Pinho, P. J. S. G. Ferreira, S. P. Garcia and J. M. O. S. Rodrigues, *On finding
minimal absent words*, BMC Bioinformatics 10 (2009), 137, subsection "Basic definitions", the set
of enclosing pairs defined before Definition 1. -/
def enclosingPairs (S α : List σ) : Finset (Option σ × Option σ) :=
  ((occurrences α S).map fun p => (leftChar S p, rightChar S α p)).toFinset

theorem mem_leftChars {S α : List σ} {c : Option σ} :
    c ∈ leftChars S α ↔ ∃ p, MatchAt α S p ∧ leftChar S p = c := by
  simp [leftChars, mem_occurrences_iff]

theorem mem_rightChars {S α : List σ} {c : Option σ} :
    c ∈ rightChars S α ↔ ∃ p, MatchAt α S p ∧ rightChar S α p = c := by
  simp [rightChars, mem_occurrences_iff]

theorem mem_enclosingPairs {S α : List σ} {e : Option σ × Option σ} :
    e ∈ enclosingPairs S α ↔ ∃ p, MatchAt α S p ∧ (leftChar S p, rightChar S α p) = e := by
  simp [enclosingPairs, mem_occurrences_iff]

theorem some_mem_leftChars {S α : List σ} {l : σ} :
    some l ∈ leftChars S α ↔ l :: α <:+: S := by
  rw [mem_leftChars, ← exists_matchAt_iff_isInfix]
  constructor
  · rintro ⟨_ | p, h, hl⟩
    · simp at hl
    · exact ⟨p, matchAt_cons_iff.mpr ⟨h, hl⟩⟩
  · rintro ⟨p, h⟩
    exact ⟨p + 1, matchAt_cons_iff.mp h⟩

theorem some_mem_rightChars {S α : List σ} {r : σ} :
    some r ∈ rightChars S α ↔ α ++ [r] <:+: S := by
  rw [mem_rightChars, ← exists_matchAt_iff_isInfix]
  constructor
  · rintro ⟨p, h, hr⟩
    exact ⟨p, matchAt_append_singleton_iff.mpr ⟨h, hr⟩⟩
  · rintro ⟨p, h⟩
    exact ⟨p, matchAt_append_singleton_iff.mp h⟩

theorem some_some_mem_enclosingPairs {S α : List σ} {l r : σ} :
    (some l, some r) ∈ enclosingPairs S α ↔ l :: (α ++ [r]) <:+: S := by
  rw [mem_enclosingPairs, ← exists_matchAt_iff_isInfix]
  constructor
  · rintro ⟨_ | p, h, he⟩
    · simp at he
    · obtain ⟨hl, hr⟩ := Prod.mk.inj he
      exact ⟨p, matchAt_cons_append_singleton_iff.mpr ⟨h, hl, hr⟩⟩
  · rintro ⟨p, h⟩
    obtain ⟨h, hl, hr⟩ := matchAt_cons_append_singleton_iff.mp h
    exact ⟨p + 1, h, by rw [hl, hr]⟩

end Enclosing

/-! ### Minimal absent words -/

-- A word of length at least two splits into its first letter, a middle and its last letter.
private theorem exists_cons_append_singleton {γ : List σ} (h : 2 ≤ γ.length) :
    ∃ l α r, γ = l :: (α ++ [r]) := by
  obtain _ | ⟨l, s⟩ := γ
  · simp at h
  · have hs : s ≠ [] := by
      rintro rfl
      simp at h
    exact ⟨l, s.dropLast, s.getLast hs, by rw [List.dropLast_append_getLast hs]⟩

-- Theorem 1 of Pinho et al., also for a middle `α` that is empty: if `l :: (α ++ [r])` is minimal
-- absent, an occurrence of `l :: α` and one of `α ++ [r]` give a maximal repeated pair of `α`.
theorem isMaximalRepeat_of_isMinimalAbsent {S α : List σ} {l r : σ}
    (h : IsMinimalAbsent S (l :: (α ++ [r]))) : IsMaximalRepeat S α := by
  obtain ⟨hn, hl, hr⟩ := isMinimalAbsent_cons_append_iff.mp h
  obtain ⟨p, hp⟩ := (exists_matchAt_iff_isInfix _ _).mpr hl
  obtain ⟨q, hq⟩ := (exists_matchAt_iff_isInfix _ _).mpr hr
  obtain ⟨hp, hpl⟩ := matchAt_cons_iff.mp hp
  obtain ⟨hq, hqr⟩ := matchAt_append_singleton_iff.mp hq
  have hleft : leftChar S (p + 1) ≠ leftChar S q := by
    rw [hpl]
    intro he
    obtain _ | q := q
    · simp at he
    · exact hn ((exists_matchAt_iff_isInfix _ _).mp
        ⟨q, matchAt_cons_append_singleton_iff.mpr ⟨hq, he.symm, hqr⟩⟩)
  have hright : rightChar S α (p + 1) ≠ rightChar S α q := by
    rw [hqr]
    intro he
    exact hn ((exists_matchAt_iff_isInfix _ _).mp
      ⟨p, matchAt_cons_append_singleton_iff.mpr ⟨hp, hpl, he⟩⟩)
  exact ⟨p + 1, q, fun he => hleft (by rw [he]), hp, hq, hleft, hright⟩

-- Theorem 2 of Pinho et al., in the sense of `IsMinimalAbsent` (length at least two), for any
-- middle `α`: given `l` left of some occurrence of `α` and `r` right of some occurrence,
-- `l :: (α ++ [r])` is minimal absent exactly when no occurrence of `α` is enclosed by `l`, `r`.
theorem isMinimalAbsent_iff_not_mem_enclosingPairs [DecidableEq σ] {S α : List σ} {l r : σ}
    (hl : some l ∈ leftChars S α) (hr : some r ∈ rightChars S α) :
    IsMinimalAbsent S (l :: (α ++ [r])) ↔ (some l, some r) ∉ enclosingPairs S α := by
  rw [isMinimalAbsent_cons_append_iff, some_some_mem_enclosingPairs]
  rw [some_mem_leftChars] at hl
  rw [some_mem_rightChars] at hr
  tauto

-- The minimal absent words of length at least three are the words `l :: (α ++ [r])` with `α` a
-- nonempty maximal repeat and `(l, r)` a pair of letters that Theorem 2 accepts.
theorem isMinimalAbsent_iff_exists_isMaximalRepeat [DecidableEq σ] {S γ : List σ} :
    (3 ≤ γ.length ∧ IsMinimalAbsent S γ) ↔ ∃ α l r, IsMaximalRepeat S α ∧ α ≠ [] ∧
      some l ∈ leftChars S α ∧ some r ∈ rightChars S α ∧
        (some l, some r) ∉ enclosingPairs S α ∧ γ = l :: (α ++ [r]) := by
  constructor
  · rintro ⟨hlen, h⟩
    obtain ⟨l, α, r, rfl⟩ := exists_cons_append_singleton (by omega : 2 ≤ γ.length)
    obtain ⟨hn, hl, hr⟩ := isMinimalAbsent_cons_append_iff.mp h
    refine ⟨α, l, r, isMaximalRepeat_of_isMinimalAbsent h, ?_, some_mem_leftChars.mpr hl,
      some_mem_rightChars.mpr hr, some_some_mem_enclosingPairs.not.mpr hn, rfl⟩
    rintro rfl
    simp at hlen
  · rintro ⟨α, l, r, -, hα, hl, hr, he, rfl⟩
    refine ⟨?_, (isMinimalAbsent_iff_not_mem_enclosingPairs hl hr).mpr he⟩
    have := List.length_pos_iff.mpr hα
    simp only [List.length_cons, List.length_append]
    omega

-- For `S = ab` with `a ≠ b`, the empty middle, `l = b` and `r = a` satisfy the hypotheses of
-- Theorem 2 and enclose no occurrence, yet `ba` is not a minimal absent word of length at least
-- three: Theorem 2 needs a nonempty middle.
theorem nil_middle_counterexample [DecidableEq σ] {a b : σ} (hab : a ≠ b) :
    some b ∈ leftChars [a, b] [] ∧ some a ∈ rightChars [a, b] [] ∧
      (some b, some a) ∉ enclosingPairs [a, b] [] ∧
        ¬ (3 ≤ [b, a].length ∧ IsMinimalAbsent [a, b] [b, a]) := by
  refine ⟨some_mem_leftChars.mpr ⟨[a], [], rfl⟩, some_mem_rightChars.mpr ⟨[], [b], rfl⟩, ?_,
    by simp⟩
  rw [some_some_mem_enclosingPairs]
  intro h
  have := h.eq_of_length (by simp)
  simp only [List.nil_append, List.cons.injEq, and_true] at this
  exact hab this.1.symm

/-! ### Counting -/

section Count

-- A maximal repeat occurs at two positions whose right characters differ.
private def RightBranching (S α : List σ) : Prop :=
  ∃ p₁ p₂, MatchAt α S p₁ ∧ MatchAt α S p₂ ∧ rightChar S α p₁ ≠ rightChar S α p₂

private theorem rightBranching_of_isMaximalRepeat {S α : List σ} (h : IsMaximalRepeat S α) :
    RightBranching S α := by
  obtain ⟨p₁, p₂, -, h₁, h₂, -, hr⟩ := h
  exact ⟨p₁, p₂, h₁, h₂, hr⟩

section Mark

variable [DecidableEq σ]

-- The last occurrence of `α`.
private def top (S α : List σ) : ℕ := (occurrences α S).toFinset.sup id

-- The occurrences of `α` whose right character differs from that of the last occurrence.
private def alt (S α : List σ) : Finset ℕ :=
  (occurrences α S).toFinset.filter fun p => rightChar S α p ≠ rightChar S α (top S α)

private theorem mem_alt {S α : List σ} {p : ℕ} :
    p ∈ alt S α ↔ MatchAt α S p ∧ rightChar S α p ≠ rightChar S α (top S α) := by
  simp only [alt, Finset.mem_filter, List.mem_toFinset, mem_occurrences_iff]

-- The last occurrence of `α` whose right character differs from that of the last occurrence.
private def mark (S α : List σ) : ℕ := (alt S α).sup id

private theorem le_top {S α : List σ} {p : ℕ} (h : MatchAt α S p) : p ≤ top S α :=
  Finset.le_sup (f := id) (List.mem_toFinset.mpr ((mem_occurrences_iff _ _ _).mpr h))

private theorem top_matchAt {S α : List σ} (h : RightBranching S α) : MatchAt α S (top S α) := by
  obtain ⟨p₁, -, h₁, -⟩ := h
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup (occurrences α S).toFinset
    ⟨p₁, List.mem_toFinset.mpr ((mem_occurrences_iff _ _ _).mpr h₁)⟩ id
  rw [top, he]
  exact (mem_occurrences_iff _ _ _).mp (List.mem_toFinset.mp hi)

private theorem le_mark {S α : List σ} {p : ℕ} (h : p ∈ alt S α) : p ≤ mark S α :=
  Finset.le_sup (f := id) h

private theorem mark_mem_alt {S α : List σ} (h : RightBranching S α) : mark S α ∈ alt S α := by
  obtain ⟨p₁, p₂, h₁, h₂, hr⟩ := h
  have hne : (alt S α).Nonempty := by
    by_cases h : rightChar S α p₁ = rightChar S α (top S α)
    · exact ⟨p₂, mem_alt.mpr ⟨h₂, fun h' => hr (h.trans h'.symm)⟩⟩
    · exact ⟨p₁, mem_alt.mpr ⟨h₁, h⟩⟩
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup (alt S α) hne id
  rw [mark, he]
  exact hi

private theorem mark_lt {S α : List σ} (h : RightBranching S α) : mark S α < S.length := by
  obtain ⟨hm, hne⟩ := mem_alt.mp (mark_mem_alt h)
  have h₁ : mark S α ≤ top S α := le_top hm
  have h₂ : mark S α ≠ top S α := fun he => hne (by rw [he])
  have h₃ : top S α ≤ S.length := (top_matchAt h).1
  omega

-- Two right-branching words with the same mark, one a prefix of the other, are equal: otherwise
-- the last occurrence of the longer word would be a later mark of the shorter one.
private theorem eq_of_mark_eq_of_prefix {S α β : List σ} (hα : RightBranching S α)
    (hβ : RightBranching S β) (he : mark S α = mark S β) (hp : α <+: β) : α = β := by
  by_contra hne
  have hlen : α.length < β.length := by
    have := hp.length_le
    have : α.length ≠ β.length := fun h => hne (hp.eq_of_length h)
    omega
  have ht := top_matchAt hβ
  obtain ⟨hq, hqr⟩ := mem_alt.mp (mark_mem_alt hβ)
  have hlt : mark S β < top S β := by
    have h₁ : mark S β ≤ top S β := le_top hq
    have h₂ : mark S β ≠ top S β := fun h => hqr (by rw [h])
    omega
  have hαt : MatchAt α S (top S β) := ⟨ht.1, hp.trans ht.2⟩
  have hsame : rightChar S α (top S β) = rightChar S α (mark S β) := by
    rw [rightChar, rightChar, getElem?_add_of_matchAt ht hlen, getElem?_add_of_matchAt hq hlen]
  obtain ⟨-, hαr⟩ := mem_alt.mp (mark_mem_alt hα)
  rw [he, ← hsame] at hαr
  have := le_mark (mem_alt.mpr ⟨hαt, hαr⟩)
  omega

end Mark

-- (a) A string has at most as many maximal repeats as letters.
theorem encard_isMaximalRepeat_le (S : List σ) :
    {α | IsMaximalRepeat S α}.encard ≤ S.length := by
  classical
  have hmaps : Set.MapsTo (mark S) {α | IsMaximalRepeat S α} (Finset.range S.length : Set ℕ) :=
    fun α hα => by
      simpa using mark_lt (rightBranching_of_isMaximalRepeat hα)
  have hinj : Set.InjOn (mark S) {α | IsMaximalRepeat S α} := by
    intro α hα β hβ he
    have hα' := rightBranching_of_isMaximalRepeat hα
    have hβ' := rightBranching_of_isMaximalRepeat hβ
    rcases List.prefix_or_prefix_of_prefix (mem_alt.mp (mark_mem_alt hα')).1.2
        ((congrArg (MatchAt β S) he).mpr (mem_alt.mp (mark_mem_alt hβ')).1).2 with hp | hp
    · exact eq_of_mark_eq_of_prefix hα' hβ' he hp
    · exact (eq_of_mark_eq_of_prefix hβ' hα' he.symm hp).symm
  calc {α | IsMaximalRepeat S α}.encard ≤ ((Finset.range S.length : Finset ℕ) : Set ℕ).encard :=
        Set.encard_le_encard_of_injOn hmaps hinj
    _ = S.length := by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

-- (a) Over a finite alphabet, a string has at most `|S| |σ|²` minimal absent words of length at
-- least three.
theorem encard_isMinimalAbsent_le [Fintype σ] (S : List σ) :
    {γ | 3 ≤ γ.length ∧ IsMinimalAbsent S γ}.encard ≤ S.length * Fintype.card σ ^ 2 := by
  let f : List σ × σ × σ → List σ := fun x => x.2.1 :: (x.1 ++ [x.2.2])
  have hsub : {γ | 3 ≤ γ.length ∧ IsMinimalAbsent S γ} ⊆
      f '' ({α | IsMaximalRepeat S α} ×ˢ (Set.univ : Set (σ × σ))) := by
    rintro γ ⟨hlen, hγ⟩
    obtain ⟨l, α, r, rfl⟩ := exists_cons_append_singleton (by omega : 2 ≤ γ.length)
    exact ⟨(α, l, r), ⟨isMaximalRepeat_of_isMinimalAbsent hγ, trivial⟩, rfl⟩
  calc {γ | 3 ≤ γ.length ∧ IsMinimalAbsent S γ}.encard
      ≤ (f '' ({α | IsMaximalRepeat S α} ×ˢ (Set.univ : Set (σ × σ)))).encard :=
        Set.encard_le_encard hsub
    _ ≤ ({α | IsMaximalRepeat S α} ×ˢ (Set.univ : Set (σ × σ))).encard := Set.encard_image_le _ _
    _ = {α | IsMaximalRepeat S α}.encard * (Set.univ : Set (σ × σ)).encard := Set.encard_prod
    _ ≤ (S.length : ℕ∞) * ((Fintype.card σ ^ 2 : ℕ) : ℕ∞) := by
        gcongr
        · exact encard_isMaximalRepeat_le S
        · rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_prod, sq]
    _ = (S.length * Fintype.card σ ^ 2 : ℕ) := by push_cast; rfl

end Count

/-! ### Left and right diversity -/

-- The empty word is a maximal repeat of every nonempty string: its occurrences at `0` and at `|S|`
-- have the left characters `#` and `S[|S| - 1]` and the right characters `S[0]` and `†`.
theorem isMaximalRepeat_nil {S : List σ} (h : S ≠ []) : IsMaximalRepeat S [] := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil h
  refine ⟨0, xs.length + 1, by omega, ⟨Nat.zero_le _, List.nil_prefix⟩,
    ⟨by simp, List.nil_prefix⟩, ?_, ?_⟩
  · simp
  · simp [rightChar]

-- Two occurrences with different left characters and two with different right characters give a
-- maximal repeated pair.
theorem isMaximalRepeat_of_leftChar_ne_of_rightChar_ne {S α : List σ} {i j p q : ℕ}
    (hi : MatchAt α S i) (hj : MatchAt α S j) (hl : leftChar S i ≠ leftChar S j)
    (hp : MatchAt α S p) (hq : MatchAt α S q) (hr : rightChar S α p ≠ rightChar S α q) :
    IsMaximalRepeat S α := by
  by_cases hij : rightChar S α i = rightChar S α j
  · obtain ⟨k, hk, hkr⟩ : ∃ k, MatchAt α S k ∧ rightChar S α k ≠ rightChar S α i := by
      by_cases hpi : rightChar S α p = rightChar S α i
      · exact ⟨q, hq, fun h => hr (hpi.trans h.symm)⟩
      · exact ⟨p, hp, hpi⟩
    by_cases hki : leftChar S k = leftChar S i
    · have hkj : leftChar S k ≠ leftChar S j := by rwa [hki]
      rw [hij] at hkr
      exact ⟨k, j, fun h => hkj (by rw [h]), hk, hj, hkj, hkr⟩
    · exact ⟨k, i, fun h => hki (by rw [h]), hk, hi, hki, hkr⟩
  · exact ⟨i, j, fun h => hl (by rw [h]), hi, hj, hl, hij⟩

/-! ### The suffix tree -/

section SuffixTree

open Cslib.Algorithms.Lean (RadixTrie)
open Cslib.Algorithms.Lean.SuffixTree

-- A word tagged with `some` starts the terminated suffix at `i ≤ |S|` exactly when it occurs
-- at `i`.
private theorem map_some_prefix_terminated_drop_iff {S α : List σ} {i : ℕ} (hi : i ≤ S.length) :
    α.map some <+: (terminated S).drop i ↔ MatchAt α S i := by
  rw [terminated_drop S hi, matchAt_iff]
  constructor
  · exact fun h => ⟨hi, isPrefix_of_map_some_prefix_append_none h⟩
  · exact fun h => (h.2.map some).trans (List.prefix_append _ _)

-- In the terminated suffix at an occurrence of `α`, the symbol after `α` is its right
-- character, the terminator standing for `†`.
private theorem map_some_append_prefix_terminated_drop {S α : List σ} {i : ℕ} (h : MatchAt α S i) :
    α.map some ++ [rightChar S α i] <+: (terminated S).drop i := by
  rw [append_singleton_prefix_iff, map_some_prefix_terminated_drop_iff h.1, List.length_map]
  refine ⟨h, ?_⟩
  have hlen := h.2.length_le
  rw [List.length_drop] at hlen
  rw [terminated_drop S h.1, rightChar]
  by_cases hlt : α.length < S.length - i
  · rw [List.getElem?_append_left (by rw [List.length_map, List.length_drop]; exact hlt),
      List.getElem?_map, List.getElem?_drop,
      List.getElem?_eq_getElem (by omega : i + α.length < S.length)]
    rfl
  · have he : α.length = S.length - i := by omega
    have h0 : S[i + α.length]? = none := List.getElem?_eq_none (by omega)
    rw [List.getElem?_append_right (by rw [List.length_map, List.length_drop]; omega), h0]
    simp [he]

-- A path below which the terminated suffix at `i` continues tags an occurrence at `i`.
private theorem exists_map_some_of_append_cons_eq {S : List σ} {w s : List (Option σ)}
    {c : Option σ} {i : ℕ} (hi : i ≤ S.length) (h : w ++ c :: s = (terminated S).drop i) :
    ∃ α : List σ, w = α.map some ∧ MatchAt α S i := by
  rw [terminated_drop S hi] at h
  have hw : w <+: (S.drop i).map some := by
    refine List.prefix_of_prefix_length_le ⟨c :: s, h⟩ (List.prefix_append _ [none]) ?_
    have := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_map, List.length_drop,
      List.length_nil] at this ⊢
    omega
  refine ⟨(S.drop i).take w.length, ?_, hi, List.take_prefix _ _⟩
  rw [List.map_take]
  exact List.prefix_iff_eq_take.mp hw

-- The symbol after an occurrence, read off a terminated suffix, is its right character.
private theorem rightChar_eq_of_append_cons_eq {S α : List σ} {s : List (Option σ)} {a : Option σ}
    {i : ℕ} (hi : i ≤ S.length) (h : α.map some ++ a :: s = (terminated S).drop i) :
    MatchAt α S i ∧ rightChar S α i = a := by
  have hm : MatchAt α S i := (map_some_prefix_terminated_drop_iff hi).mp ⟨a :: s, h⟩
  refine ⟨hm, ?_⟩
  have := (append_singleton_prefix_iff.mp (map_some_append_prefix_terminated_drop hm)).2
  rw [← h, List.getElem?_append_right (le_refl _), Nat.sub_self] at this
  simpa using this.symm

variable [DecidableEq σ]

-- The entries of the suffix tree are its terminated suffixes, each with its starting position.
private theorem mem_suffixTree_entries {S : List σ} {k : List (Option σ)} {i : ℕ} :
    (k, i) ∈ (suffixTree S).entries ↔ i ≤ S.length ∧ k = (terminated S).drop i := by
  rw [← RadixTrie.lookup_eq_some_iff_mem_entries (valid_suffixTree S)]
  exact ⟨eq_drop_of_lookup_suffixTree, fun ⟨hi, hk⟩ => hk ▸ lookup_suffix hi⟩

/-- **Left-diverse internal node of the suffix tree of a string.** For a finite string `S` over an
alphabet `σ` with decidable equality and a list `w` of letters of `σ` and terminators (`none`), `w`
is the path label of a left-diverse internal node of the suffix tree of `S` (the radix trie of the
suffixes of `S` with a terminator appended, each stored with its starting position) when some node
of the suffix tree, reached from the root along whole edges whose labels spell `w`, has at least
one child and stores below it two suffixes whose starting positions have different left
characters. The left character of position `p` is `S[p - 1]`, or a virtual start character `#`
outside `σ` when `p = 0`.

Source: A. J. Pinho, P. J. S. G. Ferreira, S. P. Garcia and J. M. O. S. Rodrigues, *On finding
minimal absent words*, BMC Bioinformatics 10 (2009), 137, subsection "Suffix trees", Definitions 4
and 5. -/
def IsLeftDiverseInternalLabel (S : List σ) (w : List (Option σ)) : Prop :=
  ∃ u, (w, u) ∈ RadixTrie.labeledNodes [] (suffixTree S) ∧ 0 < RadixTrie.numChildren u ∧
    ∃ k₁ i k₂ j, (k₁, i) ∈ u.entries ∧ (k₂, j) ∈ u.entries ∧ leftChar S i ≠ leftChar S j

-- (b) The maximal repeats are the path labels of the left-diverse internal nodes of the suffix
-- tree, and no such label holds the terminator (Pinho et al., subsection "Suffix trees").
theorem isLeftDiverseInternalLabel_iff {S : List σ} {w : List (Option σ)} :
    IsLeftDiverseInternalLabel S w ↔ ∃ α, IsMaximalRepeat S α ∧ w = α.map some := by
  have ht := valid_suffixTree S
  constructor
  · rintro ⟨u, hu, harity, k₁, i, k₂, j, hi, hj, hlr⟩
    obtain ⟨q, hq, huv, hcomp, hent, hfork⟩ := ht.exists_of_mem_labeledNodes [] hu
    rw [List.nil_append] at hq
    subst hq
    obtain ⟨v, es⟩ := u
    obtain ⟨e, he⟩ : ∃ e, e ∈ es :=
      List.exists_mem_of_ne_nil es (by rintro rfl; simp [RadixTrie.numChildren] at harity)
    obtain ⟨hne, hd, hv, hc⟩ := huv
    obtain ⟨s', b', hb'⟩ := (hv e he).exists_mem_entries (hc e he)
    obtain ⟨hb'le, hb'eq⟩ := mem_suffixTree_entries.mp
      ((hent (e.1 ++ s') b').mpr
        ((RadixTrie.Valid.mem_entries_node_append_iff (.node hne hd hv hc) he s' b').mpr hb'))
    obtain ⟨c, l', hl'⟩ := List.exists_cons_of_ne_nil (hne e he)
    obtain ⟨α, rfl, -⟩ := exists_map_some_of_append_cons_eq (w := w) (c := c) (s := l' ++ s')
      hb'le (by rw [← hb'eq, hl']; rfl)
    obtain ⟨hile, hieq⟩ := mem_suffixTree_entries.mp ((hent k₁ i).mpr hi)
    obtain ⟨hjle, hjeq⟩ := mem_suffixTree_entries.mp ((hent k₂ j).mpr hj)
    have hmi : MatchAt α S i := (map_some_prefix_terminated_drop_iff hile).mp ⟨k₁, hieq⟩
    have hmj : MatchAt α S j := (map_some_prefix_terminated_drop_iff hjle).mp ⟨k₂, hjeq⟩
    refine ⟨α, ?_, rfl⟩
    obtain ⟨p, p', hp, hp', hpr⟩ : ∃ p p', MatchAt α S p ∧ MatchAt α S p' ∧
        rightChar S α p ≠ rightChar S α p' := by
      by_cases hα : α = []
      · subst hα
        have hS : S ≠ [] := by
          rintro rfl
          have hi0 : i = 0 := by simpa using hile
          have hj0 : j = 0 := by simpa using hjle
          exact hlr (by rw [hi0, hj0])
        obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hS
        refine ⟨0, S.length, ⟨Nat.zero_le _, List.nil_prefix⟩, ⟨le_rfl, List.nil_prefix⟩, ?_⟩
        simp [rightChar, hx]
      · rcases hcomp (by simpa using hα) with hval | h2
        · obtain ⟨v₀, rfl⟩ := Option.ne_none_iff_exists'.mp hval
          have h0 : ([], v₀) ∈ (RadixTrie.node (some v₀) es).entries := by
            simp [RadixTrie.entries]
          obtain ⟨hv₀, h0eq⟩ := mem_suffixTree_entries.mp ((hent [] v₀).mpr h0)
          rw [List.append_nil, terminated_drop S hv₀] at h0eq
          have : none ∈ α.map some := by rw [h0eq]; simp
          simp at this
        · obtain ⟨a, b, hab, ⟨s, x, hx⟩, z, y, hy⟩ := hfork h2
          obtain ⟨hxle, hxeq⟩ := mem_suffixTree_entries.mp hx
          obtain ⟨hyle, hyeq⟩ := mem_suffixTree_entries.mp hy
          obtain ⟨hmx, hrx⟩ := rightChar_eq_of_append_cons_eq hxle hxeq
          obtain ⟨hmy, hry⟩ := rightChar_eq_of_append_cons_eq hyle hyeq
          exact ⟨x, y, hmx, hmy, by rw [hrx, hry]; exact hab⟩
    exact isMaximalRepeat_of_leftChar_ne_of_rightChar_ne hmi hmj hlr hp hp' hpr
  · rintro ⟨α, ⟨p₁, p₂, -, h₁, h₂, hl, hr⟩, rfl⟩
    obtain ⟨s₁, hs₁⟩ := map_some_append_prefix_terminated_drop h₁
    obtain ⟨s₂, hs₂⟩ := map_some_append_prefix_terminated_drop h₂
    have he₁ : (α.map some ++ rightChar S α p₁ :: s₁, p₁) ∈ (suffixTree S).entries :=
      mem_suffixTree_entries.mpr ⟨h₁.1, by rw [← hs₁]; simp⟩
    have he₂ : (α.map some ++ rightChar S α p₂ :: s₂, p₂) ∈ (suffixTree S).entries :=
      mem_suffixTree_entries.mpr ⟨h₂.1, by rw [← hs₂]; simp⟩
    obtain ⟨u, hu, h2⟩ := ht.exists_mem_labeledNodes [] (α.map some)
      ⟨rightChar S α p₁, rightChar S α p₂, hr, ⟨s₁, p₁, he₁⟩, s₂, p₂, he₂⟩
    rw [List.nil_append] at hu
    obtain ⟨q, hq, -, -, hent, -⟩ := ht.exists_of_mem_labeledNodes [] hu
    rw [List.nil_append] at hq
    subst hq
    exact ⟨u, hu, by omega, _, p₁, _, p₂, (hent _ _).mp he₁, (hent _ _).mp he₂, hl⟩

end SuffixTree

/-! ### The suffix array, the LCP array and the Burrows–Wheeler transform -/

section SuffixArray

open Cslib.Algorithms.Lean.SuffixArray
open BWT (withSentinel bwt map_coe_prefix_append_bot_cons_iff)
open SuffixArrayBWT (bwt_eq_map_suffixArray length_withSentinel suffix_withSentinel
  getD_suffixArray_le)
open SuffixArraySearch (prefix_suffixArray_of_le_of_le)

-- A virtual character as a symbol of the text with sentinel: `none` is the sentinel `⊥`.
private def toBot : Option σ → WithBot σ
  | none => ⊥
  | some c => c

private theorem toBot_injective : Function.Injective (toBot (σ := σ)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [toBot]

-- If `f a ≠ f b` with `a ≤ b`, then `f` changes between some `m` and `m + 1` in `[a, b]`.
private theorem exists_ne_succ {β : Type*} (f : ℕ → β) {a b : ℕ} (hab : a ≤ b) (h : f a ≠ f b) :
    ∃ m, a ≤ m ∧ m < b ∧ f m ≠ f (m + 1) := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd rfl h
  | succ b hab ih =>
    by_cases hb : f a = f b
    · exact ⟨b, hab, Nat.lt_succ_self b, by rwa [← hb]⟩
    · obtain ⟨m, h₁, h₂, h₃⟩ := ih hb
      exact ⟨m, h₁, by omega, h₃⟩

private theorem map_coe_prefix_suffix_iff {S α : List σ} {p : ℕ} (hp : p ≤ S.length) :
    α.map (↑) <+: suffix (withSentinel S) p ↔ MatchAt α S p := by
  rw [suffix_withSentinel S p hp, map_coe_prefix_append_bot_cons_iff, matchAt_iff]
  exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩

private theorem getElem?_suffix_length {S α : List σ} {p : ℕ} (h : MatchAt α S p) :
    (suffix (withSentinel S) p)[α.length]? = some (toBot (rightChar S α p)) := by
  have hlen := h.2.length_le
  rw [List.length_drop] at hlen
  rw [suffix_withSentinel S p h.1, rightChar]
  by_cases hlt : α.length < S.length - p
  · rw [List.getElem?_append_left (by rw [List.length_map, List.length_drop]; exact hlt),
      List.getElem?_map, List.getElem?_drop,
      List.getElem?_eq_getElem (by omega : p + α.length < S.length)]
    rfl
  · have he : α.length = S.length - p := by omega
    have h0 : S[p + α.length]? = none := List.getElem?_eq_none (by omega)
    rw [List.getElem?_append_right (by rw [List.length_map, List.length_drop]; omega), h0]
    simp [he, toBot]

variable [LinearOrder σ]

private theorem length_suffixArray_withSentinel (S : List σ) :
    (suffixArray (withSentinel S)).length = S.length + 1 := by
  rw [suffixArray_length, length_withSentinel]

private theorem exists_row {S : List σ} {p : ℕ} (hp : p ≤ S.length) :
    ∃ k < S.length + 1, (suffixArray (withSentinel S)).getD k 0 = p := by
  obtain ⟨k, hk, he⟩ := exists_getD_suffixArray_eq (s := withSentinel S) (p := p)
    (by rw [length_withSentinel]; omega)
  exact ⟨k, by rwa [length_withSentinel] at hk, he⟩

-- The Burrows–Wheeler symbol of a row is the left character of its position, `⊥` for `#`.
private theorem getD_bwt {S : List σ} {k : ℕ} (hk : k < S.length + 1) :
    (bwt S).getD k ⊥ = toBot (leftChar S ((suffixArray (withSentinel S)).getD k 0)) := by
  have hlen : k < (suffixArray (withSentinel S)).length := by
    rwa [length_suffixArray_withSentinel]
  have hp := getD_suffixArray_le S hk
  rw [bwt_eq_map_suffixArray, List.getD_eq_getElem _ _ (by simpa using hlen), List.getElem_map,
    ← List.getD_eq_getElem _ 0 hlen]
  generalize (suffixArray (withSentinel S)).getD k 0 = p at hp ⊢
  obtain _ | q := p
  · simp [withSentinel, toBot]
  · rw [show q + 1 + S.length = q + (S.length + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), leftChar_succ, List.getElem?_eq_getElem (by omega)]
    simp [withSentinel, toBot, List.getD_eq_getElem?_getD, List.getElem?_append_left,
      (by omega : q < S.length)]

private theorem getD_lcpArray {S : List σ} {k : ℕ} (hk : k < S.length) :
    (lcpArray (withSentinel S)).getD k 0 =
      lcp (suffix (withSentinel S) ((suffixArray (withSentinel S)).getD k 0))
        (suffix (withSentinel S) ((suffixArray (withSentinel S)).getD (k + 1) 0)) :=
  getD_adjLcp_eq_lcp _ _ k (by rw [length_suffixArray_withSentinel]; omega)

-- (b) The maximal repeats, read off the suffix array of `S` with a sentinel appended, its LCP
-- array and the Burrows–Wheeler transform: `α` is the longest common prefix of two adjacent rows
-- (an lcp-interval), and two rows that start with `α` have different Burrows–Wheeler symbols.
theorem isMaximalRepeat_iff_suffixArray {S α : List σ} :
    IsMaximalRepeat S α ↔
      (∃ k < S.length, (lcpArray (withSentinel S)).getD k 0 = α.length ∧
        α.map (↑) <+: suffix (withSentinel S) ((suffixArray (withSentinel S)).getD (k + 1) 0)) ∧
      ∃ k₁ < S.length + 1, ∃ k₂ < S.length + 1,
        α.map (↑) <+: suffix (withSentinel S) ((suffixArray (withSentinel S)).getD k₁ 0) ∧
        α.map (↑) <+: suffix (withSentinel S) ((suffixArray (withSentinel S)).getD k₂ 0) ∧
        (bwt S).getD k₁ ⊥ ≠ (bwt S).getD k₂ ⊥ := by
  -- the row of rank `r` and the symbol after `α` in it
  let row : ℕ → List (WithBot σ) := fun r =>
    suffix (withSentinel S) ((suffixArray (withSentinel S)).getD r 0)
  let sym : ℕ → Option (WithBot σ) := fun r => (row r)[α.length]?
  have hocc : ∀ r < S.length + 1, α.map (↑) <+: row r →
      MatchAt α S ((suffixArray (withSentinel S)).getD r 0) ∧
        sym r = some (toBot (rightChar S α ((suffixArray (withSentinel S)).getD r 0))) := by
    intro r hr hpre
    have hm := (map_coe_prefix_suffix_iff (getD_suffixArray_le S hr)).mp hpre
    exact ⟨hm, getElem?_suffix_length hm⟩
  -- adjacent rows that start with `α` and differ right after it have `α` as longest common prefix
  have hlcp : ∀ m < S.length, α.map (↑) <+: row m → α.map (↑) <+: row (m + 1) →
      sym m ≠ sym (m + 1) → (lcpArray (withSentinel S)).getD m 0 = α.length := by
    intro m hm h₁ h₂ hne
    obtain ⟨-, hs⟩ := hocc m (by omega) h₁
    have hx := append_singleton_prefix_iff.mpr ⟨h₁, by rw [List.length_map]; exact hs⟩
    have hn : ¬ (α.map (↑) ++ [toBot (rightChar S α ((suffixArray (withSentinel S)).getD m 0))]
        <+: row (m + 1)) := fun h => by
      have := (append_singleton_prefix_iff.mp h).2
      rw [List.length_map] at this
      exact hne (hs.trans this.symm)
    rw [getD_lcpArray hm, lcp_eq_length_of_concat_prefix hx h₂ hn, List.length_map]
  constructor
  · rintro ⟨p₁, p₂, -, h₁, h₂, hl, hr⟩
    obtain ⟨r₁, hr₁, he₁⟩ := exists_row h₁.1
    obtain ⟨r₂, hr₂, he₂⟩ := exists_row h₂.1
    have hp₁ : α.map ((↑) : σ → WithBot σ) <+: row r₁ := by
      have := (map_coe_prefix_suffix_iff h₁.1).mpr h₁
      rwa [← he₁] at this
    have hp₂ : α.map ((↑) : σ → WithBot σ) <+: row r₂ := by
      have := (map_coe_prefix_suffix_iff h₂.1).mpr h₂
      rwa [← he₂] at this
    have hsym : sym r₁ ≠ sym r₂ := by
      rw [(hocc r₁ hr₁ hp₁).2, (hocc r₂ hr₂ hp₂).2, he₁, he₂]
      exact fun h => hr (toBot_injective (Option.some.inj h))
    refine ⟨?_, r₁, hr₁, r₂, hr₂, hp₁, hp₂, ?_⟩
    · have key : ∀ a b, a ≤ b → b < S.length + 1 → α.map (↑) <+: row a →
          α.map (↑) <+: row b → sym a ≠ sym b → ∃ k < S.length,
            (lcpArray (withSentinel S)).getD k 0 = α.length ∧ α.map (↑) <+: row (k + 1) := by
        intro a b hab hb ha' hb' hne
        obtain ⟨m, ham, hmb, hm⟩ := exists_ne_succ sym hab hne
        have hrow : ∀ c, a ≤ c → c ≤ b → α.map (↑) <+: row c := fun c hac hcb =>
          prefix_suffixArray_of_le_of_le _ _ hac hcb
            (by rw [length_withSentinel]; omega) ha' hb'
        exact ⟨m, by omega, hlcp m (by omega) (hrow m ham hmb.le) (hrow (m + 1) (by omega) hmb)
          hm, hrow (m + 1) (by omega) hmb⟩
      rcases le_total r₁ r₂ with h | h
      · exact key r₁ r₂ h hr₂ hp₁ hp₂ hsym
      · exact key r₂ r₁ h hr₁ hp₂ hp₁ (Ne.symm hsym)
    · rw [getD_bwt hr₁, getD_bwt hr₂, he₁, he₂]
      exact fun h => hl (toBot_injective h)
  · rintro ⟨⟨k, hk, hk', hpk⟩, k₁, hk₁, k₂, hk₂, hp₁, hp₂, hb⟩
    change α.map (↑) <+: row (k + 1) at hpk
    have hpk₀ : α.map (↑) <+: row k := by
      have hle : α.length ≤ lcp (row k) (row (k + 1)) := by
        rw [← getD_lcpArray hk, hk']
      have htake := take_eq_of_le_lcp hle
      have hlen : α.length ≤ (row k).length := hle.trans (lcp_le_left _ _)
      rw [List.prefix_iff_eq_take, List.length_map, htake]
      exact List.prefix_iff_eq_take.mp hpk |>.trans (by rw [List.length_map])
    obtain ⟨hm₀, hs₀⟩ := hocc k (by omega) hpk₀
    obtain ⟨hm₁, hs₁⟩ := hocc (k + 1) (by omega) hpk
    obtain ⟨hn₁, -⟩ := hocc k₁ hk₁ hp₁
    obtain ⟨hn₂, -⟩ := hocc k₂ hk₂ hp₂
    refine isMaximalRepeat_of_leftChar_ne_of_rightChar_ne hn₁ hn₂ ?_ hm₀ hm₁ ?_
    · rw [getD_bwt hk₁, getD_bwt hk₂] at hb
      exact fun h => hb (by rw [h])
    · intro hr
      have hpre₀ := append_singleton_prefix_iff.mpr ⟨hpk₀, by rw [List.length_map]; exact hs₀⟩
      have hpre₁ := append_singleton_prefix_iff.mpr ⟨hpk, by rw [List.length_map]; exact hs₁⟩
      have hgt : α.length + 1 ≤ lcp (row k) (row (k + 1)) := by
        refine le_lcp_iff.mpr ⟨le_min ?_ ?_, ?_⟩
        · simpa using hpre₀.length_le
        · simpa using hpre₁.length_le
        · have e₀ := List.prefix_iff_eq_take.mp hpre₀
          have e₁ := List.prefix_iff_eq_take.mp hpre₁
          simp only [List.length_append, List.length_map, List.length_singleton] at e₀ e₁
          rw [← e₀, ← e₁, hr]
      rw [← getD_lcpArray hk, hk'] at hgt
      omega

-- (b) The characters of Theorem 2 read off the rows of the suffix array of `S` with a sentinel
-- appended and the Burrows–Wheeler transform: `l` precedes an occurrence of `α` when a row that
-- starts with `α` has the symbol `l`; `r` follows one when a row starts with `α ++ [r]`; and both
-- enclose one when a row that starts with `α ++ [r]` has the symbol `l`.
theorem enclosing_iff_suffixArray {S α : List σ} {l r : σ} :
    (some l ∈ leftChars S α ↔ ∃ k < S.length + 1,
        α.map (↑) <+: suffix (withSentinel S) ((suffixArray (withSentinel S)).getD k 0) ∧
        (bwt S).getD k ⊥ = ↑l) ∧
    (some r ∈ rightChars S α ↔ ∃ k < S.length + 1,
        (α ++ [r]).map (↑) <+: suffix (withSentinel S) ((suffixArray (withSentinel S)).getD k 0)) ∧
    ((some l, some r) ∈ enclosingPairs S α ↔ ∃ k < S.length + 1,
        (α ++ [r]).map (↑) <+: suffix (withSentinel S) ((suffixArray (withSentinel S)).getD k 0) ∧
        (bwt S).getD k ⊥ = ↑l) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_leftChars]
    constructor
    · rintro ⟨p, hp, hl⟩
      obtain ⟨k, hk, he⟩ := exists_row hp.1
      refine ⟨k, hk, ?_, ?_⟩
      · rw [he]
        exact (map_coe_prefix_suffix_iff hp.1).mpr hp
      · rw [getD_bwt hk, he, hl]
        rfl
    · rintro ⟨k, hk, hpre, hb⟩
      refine ⟨_, (map_coe_prefix_suffix_iff (getD_suffixArray_le S hk)).mp hpre,
        toBot_injective ?_⟩
      rw [← getD_bwt hk, hb]
      rfl
  · rw [some_mem_rightChars, ← exists_matchAt_iff_isInfix]
    constructor
    · rintro ⟨p, hp⟩
      obtain ⟨k, hk, he⟩ := exists_row hp.1
      exact ⟨k, hk, by rw [he]; exact (map_coe_prefix_suffix_iff hp.1).mpr hp⟩
    · rintro ⟨k, hk, hpre⟩
      exact ⟨_, (map_coe_prefix_suffix_iff (getD_suffixArray_le S hk)).mp hpre⟩
  · rw [mem_enclosingPairs]
    constructor
    · rintro ⟨p, hp, he⟩
      obtain ⟨hl, hr⟩ := Prod.mk.inj he
      obtain ⟨k, hk, hk'⟩ := exists_row hp.1
      refine ⟨k, hk, ?_, ?_⟩
      · rw [hk']
        exact (map_coe_prefix_suffix_iff hp.1).mpr (matchAt_append_singleton_iff.mpr ⟨hp, hr⟩)
      · rw [getD_bwt hk, hk', hl]
        rfl
    · rintro ⟨k, hk, hpre, hb⟩
      obtain ⟨hp, hr⟩ := matchAt_append_singleton_iff.mp
        ((map_coe_prefix_suffix_iff (getD_suffixArray_le S hk)).mp hpre)
      have hl : leftChar S ((suffixArray (withSentinel S)).getD k 0) = some l := by
        apply toBot_injective
        rw [← getD_bwt hk, hb]
        rfl
      exact ⟨_, hp, by rw [hl, hr]⟩

end SuffixArray

open Cslib.Algorithms.Lean.SuffixArray (suffix suffixArray lcpArray) in
open BWT (withSentinel bwt) in
/-- **Minimal absent words and maximal repeats.** Let `S` be a finite string over a finite,
linearly ordered alphabet `σ` (the order serves only the suffix array and the Burrows–Wheeler
transform). Positions are zero-based, and a word `α` occurs at `p` when
`p ≤ |S|` and `α` is a prefix of `S` with its first `p` letters removed. The left character of an
occurrence at `p` is `S[p - 1]`, or a virtual start character `#` when `p = 0`, and its right
character is `S[p + |α|]`, or a virtual end character `†` when `p + |α| = |S|`; both lie outside
`σ`. Let `L_α` and `R_α` be the sets of left and right characters of the occurrences of `α`, and
`E_α` the set of their pairs, the enclosing pairs. A minimal absent word of `S` is a word `γ` with
`|γ| ≥ 3` and `IsMinimalAbsent S γ`. Then:

1. a word `γ` with `|γ| ≥ 3` satisfies `IsMinimalAbsent S γ` exactly when `γ` does not occur in `S`
   while `γ` without its first letter and `γ` without its last letter do;
2. (Theorem 1) if `lαr`, with letters `l` and `r`, is a minimal absent word, then `α` is a maximal
   repeat of `S`;
3. (Theorem 2) if `α` is nonempty and the letters `l` and `r` lie in `L_α` and `R_α`, then `lαr`
   is a minimal absent word exactly when `(l, r)` is not in `E_α`;
4. for letters `a ≠ b`, in the string `ab` the empty word `ε` has `b ∈ L_ε`, `a ∈ R_ε` and
   `(b, a) ∉ E_ε`, yet `ba` is not a minimal absent word of `ab`;
5. `S` has at most `|S|` maximal repeats and at most `|S| |σ|²` minimal absent words;
6. the path labels of the left-diverse internal nodes of the suffix tree of `S`, in the sense of
   `IsLeftDiverseInternalLabel` (an internal node is a node with a child, the root included), are
   exactly the maximal repeats of `S` with each letter `c` written `some c`; and the empty word,
   the label of the root, is a maximal repeat of `S` whenever `S` is nonempty;
7. `α` is a maximal repeat of `S` exactly when, in the suffix array of `S` with the sentinel `⊥`
   appended (the rows are the suffixes of that text in suffix-array order), some rows `k` and
   `k + 1` with `k < |S|` have LCP-array entry `|α|` and row `k + 1` starts with `α`, and two rows
   that start with `α` have different symbols in the Burrows–Wheeler transform of `S`;
8. for letters `l` and `r`: `l ∈ L_α` exactly when some row that starts with `α` has the
   Burrows–Wheeler symbol `l`; `r ∈ R_α` exactly when some row starts with `αr`; and
   `(l, r) ∈ E_α` exactly when some row that starts with `αr` has the Burrows–Wheeler symbol `l`;
9. the minimal absent words of `S` are exactly the words `lαr` with `α` a nonempty maximal repeat,
   letters `l ∈ L_α` and `r ∈ R_α`, and `(l, r)` not in `E_α`.

Source: A. J. Pinho, P. J. S. G. Ferreira, S. P. Garcia and J. M. O. S. Rodrigues, *On finding
minimal absent words*, BMC Bioinformatics 10 (2009), 137, Definitions 1–6, Theorems 1–2 and the
subsections "Suffix trees" and "Suffix arrays", <https://doi.org/10.1186/1471-2105-10-137>. -/
theorem minimalAbsentWords_maximalRepeats [LinearOrder σ] [Fintype σ] (S : List σ) :
    (∀ γ : List σ, 3 ≤ γ.length →
      (IsMinimalAbsent S γ ↔ ¬ γ <:+: S ∧ γ.tail <:+: S ∧ γ.dropLast <:+: S)) ∧
    (∀ (α : List σ) (l r : σ), 3 ≤ (l :: (α ++ [r])).length →
      IsMinimalAbsent S (l :: (α ++ [r])) → IsMaximalRepeat S α) ∧
    (∀ (α : List σ) (l r : σ), α ≠ [] → some l ∈ leftChars S α → some r ∈ rightChars S α →
      (3 ≤ (l :: (α ++ [r])).length ∧ IsMinimalAbsent S (l :: (α ++ [r])) ↔
        (some l, some r) ∉ enclosingPairs S α)) ∧
    (∀ a b : σ, a ≠ b → some b ∈ leftChars [a, b] [] ∧ some a ∈ rightChars [a, b] [] ∧
      (some b, some a) ∉ enclosingPairs [a, b] [] ∧
      ¬ (3 ≤ [b, a].length ∧ IsMinimalAbsent [a, b] [b, a])) ∧
    {α | IsMaximalRepeat S α}.encard ≤ S.length ∧
    {γ | 3 ≤ γ.length ∧ IsMinimalAbsent S γ}.encard ≤ S.length * Fintype.card σ ^ 2 ∧
    (∀ w : List (Option σ),
      IsLeftDiverseInternalLabel S w ↔ ∃ α, IsMaximalRepeat S α ∧ w = α.map some) ∧
    (S ≠ [] → IsMaximalRepeat S []) ∧
    (∀ α : List σ, IsMaximalRepeat S α ↔
      (∃ k < S.length, (lcpArray (withSentinel S)).getD k 0 = α.length ∧
        α.map (↑) <+: suffix (withSentinel S) ((suffixArray (withSentinel S)).getD (k + 1) 0)) ∧
      ∃ k₁ < S.length + 1, ∃ k₂ < S.length + 1,
        α.map (↑) <+: suffix (withSentinel S) ((suffixArray (withSentinel S)).getD k₁ 0) ∧
        α.map (↑) <+: suffix (withSentinel S) ((suffixArray (withSentinel S)).getD k₂ 0) ∧
        (bwt S).getD k₁ ⊥ ≠ (bwt S).getD k₂ ⊥) ∧
    (∀ (α : List σ) (l r : σ),
      (some l ∈ leftChars S α ↔ ∃ k < S.length + 1,
        α.map (↑) <+: suffix (withSentinel S) ((suffixArray (withSentinel S)).getD k 0) ∧
        (bwt S).getD k ⊥ = ↑l) ∧
      (some r ∈ rightChars S α ↔ ∃ k < S.length + 1,
        (α ++ [r]).map (↑) <+: suffix (withSentinel S) ((suffixArray (withSentinel S)).getD k 0)) ∧
      ((some l, some r) ∈ enclosingPairs S α ↔ ∃ k < S.length + 1,
        (α ++ [r]).map (↑) <+: suffix (withSentinel S) ((suffixArray (withSentinel S)).getD k 0) ∧
        (bwt S).getD k ⊥ = ↑l)) ∧
    (∀ γ : List σ, 3 ≤ γ.length ∧ IsMinimalAbsent S γ ↔ ∃ α l r, IsMaximalRepeat S α ∧ α ≠ [] ∧
      some l ∈ leftChars S α ∧ some r ∈ rightChars S α ∧
        (some l, some r) ∉ enclosingPairs S α ∧ γ = l :: (α ++ [r])) := by
  refine ⟨fun γ h => isMinimalAbsent_iff (by omega), fun α l r _ h =>
    isMaximalRepeat_of_isMinimalAbsent h, ?_, fun a b hab => nil_middle_counterexample hab,
    encard_isMaximalRepeat_le S, encard_isMinimalAbsent_le S,
    fun w => isLeftDiverseInternalLabel_iff, isMaximalRepeat_nil,
    fun α => isMaximalRepeat_iff_suffixArray,
    fun α l r => enclosing_iff_suffixArray, fun γ => isMinimalAbsent_iff_exists_isMaximalRepeat⟩
  intro α l r hα hl hr
  rw [← isMinimalAbsent_iff_not_mem_enclosingPairs hl hr]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have := List.length_pos_iff.mpr hα
  simp only [List.length_cons, List.length_append]
  omega

end Cslib.Bioinformatics.Indexing.MaximalRepeats
