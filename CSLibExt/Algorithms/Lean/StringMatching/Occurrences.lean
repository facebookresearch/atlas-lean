/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.StringMatching.BoyerMoore
public import CSLibExt.Algorithms.Lean.StringMatching.FiniteAutomaton
public import CSLibExt.Algorithms.Lean.StringMatching.KnuthMorrisPratt
public import CSLibExt.Algorithms.Lean.StringMatching.RabinKarp
public import CSLibExt.Algorithms.Lean.StringMatching.ZAlgorithm

/-!
# Occurrences of a pattern in a text

This module names the exact string-matching specification that the Atlas matchers share, the
increasing list of all zero-based offsets at which a pattern occurs in a text, overlapping
occurrences included, and restates the existing matchers against it.

Knuth, Morris and Pratt pose the problem as finding all positions, or only the leftmost
position, at which the pattern occurs as a contiguous substring of the text (p. 323). Their
programs align a pattern of length $m$ with the positions $p + 1$ through $p + m$ of a one-based
text (Section 2, p. 326); the zero-based offset used here is that $p$. They assume a nonempty
pattern (Section 2, p. 326). This module keeps the explicit convention of `MatchAt` for the
empty pattern: it occurs at every offset $0, 1, \dots, |t|$ and at no larger offset.

## Main definitions

- `occurrences`: the increasing list of all offsets at which a pattern occurs in a text.

## Main statements

- `mem_occurrences_iff`, `mem_occurrences_iff_take_drop`, `occurrences_pairwise_lt` and
  `eq_occurrences_iff`: the specification and its characterizations.
- `occurrences_nil` and `occurrences_eq_nil_of_length_lt`: the empty pattern and a pattern
  longer than the text.
- `head?_occurrences_eq_some_iff` and `head?_occurrences_eq_none_iff`: the least occurrence.
- `kmpSearch_ret_eq_head?_occurrences_and_time_le`: Knuth-Morris-Pratt search returns the least
  occurrence after at most $2|p| + 2|t|$ symbol comparisons.
- `naiveMatches_ret_eq_occurrences`, `finiteAutomatonMatches_ret_eq_occurrences`,
  `rabinKarpMatches_ret_eq_occurrences` and `boyerMooreMatches_ret_eq_occurrences`: the
  all-occurrence matchers return exactly the occurrences.
- `matchAt_iff_length_le_computeZ`: the occurrences read off the Z-array of the pattern followed
  by the text.

## Cost model

The only cost statement restates `kmpSearch_time_le` in the `TimeM` model of
`Cslib.Algorithms.Lean.TimeM`: one unit for each symbol comparison made while the prefix table
is built or the text is scanned; list operations, array access, arithmetic and control flow are
free. The size measures are the pattern length $|p|$ and the text length $|t|$. This module
defines no timed computation.

## References

- Donald E. Knuth, James H. Morris, Jr., and Vaughan R. Pratt, “Fast Pattern Matching in
  Strings,” *SIAM Journal on Computing* 6(2), 323–350 (1977), DOI 10.1137/0206024.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.StringMatching

universe u

variable {α : Type u}

/-- **Deciding a match at an offset.** Over a type with decidable equality, whether a pattern $p$
matches a text $t$ at a zero-based offset $k$ is decidable: it holds when $k \le |t|$ and $p$ is
a prefix of the list obtained from $t$ by dropping its first $k$ entries, and both conditions
are decidable. -/
instance decidableMatchAt [DecidableEq α] (pattern text : List α) (offset : Nat) :
    Decidable (MatchAt pattern text offset) :=
  inferInstanceAs (Decidable (offset ≤ text.length ∧ pattern <+: text.drop offset))

/-- **Occurrences of a pattern in a text.** For lists $p$ (the pattern) and $t$ (the text) over a
type with decidable equality, the occurrences of $p$ in $t$ are the offsets $k = 0, 1, \dots, |t|$
at which $p$ matches $t$, that is, at which $p$ is a prefix of the list obtained from $t$ by
dropping its first $k$ entries, listed in increasing order. Overlapping occurrences are all
listed, and the empty pattern occurs at every offset $0, 1, \dots, |t|$. -/
def occurrences [DecidableEq α] (pattern text : List α) : List Nat :=
  (List.range (text.length + 1)).filter fun offset => decide (MatchAt pattern text offset)

/-- **Membership in the occurrences.** For lists $p$ and $t$ over a type with decidable equality
and every natural number $k$, the offset $k$ is an occurrence of $p$ in $t$ if and only if $p$
matches $t$ at $k$, that is, $k \le |t|$ and $p$ is a prefix of the list obtained from $t$ by
dropping its first $k$ entries. -/
theorem mem_occurrences_iff [DecidableEq α] (pattern text : List α) (offset : Nat) :
    offset ∈ occurrences pattern text ↔ MatchAt pattern text offset := by
  simp only [occurrences, List.mem_filter, List.mem_range, Nat.lt_succ_iff,
    decide_eq_true_eq, matchAt_iff]
  tauto

/-- **Occurrences are equal windows.** For lists $p$ and $t$ over a type with decidable equality
and every natural number $s$, the offset $s$ is an occurrence of $p$ in $t$ if and only if
$s + |p| \le |t|$ and the window $t[s, s + |p|)$, made of the $|p|$ entries of $t$ that follow
its first $s$ entries, equals $p$. For a nonempty pattern this is the condition
$0 \le s \le |t| - |p|$ and $t[s, s + |p|) = p$ read in the integers; the empty pattern occurs
at every $s \le |t|$. -/
theorem mem_occurrences_iff_take_drop [DecidableEq α] (pattern text : List α) (offset : Nat) :
    offset ∈ occurrences pattern text ↔
      offset + pattern.length ≤ text.length ∧
        (text.drop offset).take pattern.length = pattern := by
  rw [mem_occurrences_iff, matchAt_iff]
  constructor
  · rintro ⟨hle, hpref⟩
    have hlen := hpref.length_le
    rw [List.length_drop] at hlen
    exact ⟨by omega, (List.prefix_iff_eq_take.mp hpref).symm⟩
  · rintro ⟨hle, heq⟩
    exact ⟨by omega, List.prefix_iff_eq_take.mpr heq.symm⟩

/-- **The occurrences are strictly increasing.** For lists $p$ and $t$ over a type with decidable
equality, the list of occurrences of $p$ in $t$ is strictly increasing; in particular, no offset
is listed twice. -/
theorem occurrences_pairwise_lt [DecidableEq α] (pattern text : List α) :
    (occurrences pattern text).Pairwise (· < ·) := by
  unfold occurrences
  exact List.Pairwise.filter _ List.pairwise_lt_range

private theorem eq_of_pairwise_lt_of_mem_iff (offsets₁ offsets₂ : List Nat)
    (h₁ : offsets₁.Pairwise (· < ·)) (h₂ : offsets₂.Pairwise (· < ·))
    (hmem : ∀ k, k ∈ offsets₁ ↔ k ∈ offsets₂) : offsets₁ = offsets₂ := by
  induction offsets₁ generalizing offsets₂ with
  | nil =>
    cases offsets₂ with
    | nil => rfl
    | cons b bs =>
      exfalso
      exact List.not_mem_nil ((hmem b).mpr List.mem_cons_self)
  | cons a as ih =>
    cases offsets₂ with
    | nil =>
      exfalso
      exact List.not_mem_nil ((hmem a).mp List.mem_cons_self)
    | cons b bs =>
      rw [List.pairwise_cons] at h₁ h₂
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exfalso
        have hain : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
        rw [List.mem_cons] at hain
        cases hain with
        | inl heq => exact absurd heq (ne_of_lt hlt)
        | inr hmem_bs => exact absurd (h₂.1 a hmem_bs) (not_lt_of_ge (le_of_lt hlt))
      · congr 1
        apply ih bs h₁.2 h₂.2
        intro k
        constructor
        · intro hkas
          have hmem' : k ∈ a :: bs := (hmem k).mp (List.mem_cons_of_mem a hkas)
          rw [List.mem_cons] at hmem'
          cases hmem' with
          | inl hka =>
            exfalso
            rw [hka] at hkas
            exact absurd (h₁.1 a hkas) (lt_irrefl a)
          | inr hkbs => exact hkbs
        · intro hkbs
          have hmem' : k ∈ a :: as := (hmem k).mpr (List.mem_cons_of_mem a hkbs)
          rw [List.mem_cons] at hmem'
          cases hmem' with
          | inl hka =>
            exfalso
            rw [hka] at hkbs
            exact absurd (h₂.1 a hkbs) (lt_irrefl a)
          | inr hkas => exact hkas
      · exfalso
        have hbin : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
        rw [List.mem_cons] at hbin
        cases hbin with
        | inl heq => exact absurd heq (ne_of_lt hgt)
        | inr hmem_as => exact absurd (h₁.1 b hmem_as) (not_lt_of_ge (le_of_lt hgt))

/-- **Characterization of the occurrence list.** For lists $p$ and $t$ over a type with decidable
equality, a list $L$ of natural numbers equals the list of occurrences of $p$ in $t$ if and only
if $L$ is strictly increasing and, for every natural number $k$, $k$ belongs to $L$ exactly when
$p$ matches $t$ at $k$. -/
theorem eq_occurrences_iff [DecidableEq α] (pattern text : List α) (offsets : List Nat) :
    offsets = occurrences pattern text ↔
      offsets.Pairwise (· < ·) ∧ ∀ offset, offset ∈ offsets ↔ MatchAt pattern text offset := by
  constructor
  · rintro rfl
    refine ⟨occurrences_pairwise_lt pattern text, fun offset => ?_⟩
    exact mem_occurrences_iff pattern text offset
  · rintro ⟨hsorted, hmem⟩
    exact eq_of_pairwise_lt_of_mem_iff _ _ hsorted (occurrences_pairwise_lt pattern text)
      fun k => (hmem k).trans (mem_occurrences_iff pattern text k).symm


/-- **Occurrences of the empty pattern.** For every text $t$ over a type with decidable equality,
the occurrences of the empty pattern in $t$ are exactly the offsets $0, 1, \dots, |t|$, in
increasing order. -/
theorem occurrences_nil [DecidableEq α] (text : List α) :
    occurrences [] text = List.range (text.length + 1) := by
  symm
  rw [eq_occurrences_iff]
  refine ⟨List.pairwise_lt_range, fun offset => ?_⟩
  simp [List.mem_range, matchAt_iff, List.nil_prefix]

/-- **A pattern longer than the text does not occur.** For lists $p$ and $t$ over a type with
decidable equality, if $t$ is strictly shorter than $p$, then $p$ has no occurrence in $t$. -/
theorem occurrences_eq_nil_of_length_lt [DecidableEq α] (pattern text : List α)
    (hlen : text.length < pattern.length) : occurrences pattern text = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro offset hmem
  rw [mem_occurrences_iff_take_drop] at hmem
  omega

/-- **The first occurrence.** For lists $p$ and $t$ over a type with decidable equality and every
natural number $k$, the first entry of the list of occurrences of $p$ in $t$ is $k$ if and only
if $p$ matches $t$ at $k$ and at no offset $j < k$. -/
theorem head?_occurrences_eq_some_iff [DecidableEq α] (pattern text : List α) (offset : Nat) :
    (occurrences pattern text).head? = some offset ↔
      MatchAt pattern text offset ∧ ∀ earlier < offset, ¬MatchAt pattern text earlier := by
  cases hl : occurrences pattern text with
  | nil =>
    simp only [List.head?_nil]
    refine iff_of_false (by simp) fun h => ?_
    rw [← mem_occurrences_iff, hl] at h
    exact List.not_mem_nil h.1
  | cons hd tl =>
    have hmem_hd : MatchAt pattern text hd := by
      have h : hd ∈ occurrences pattern text := by
        rw [hl]
        exact List.mem_cons_self
      exact (mem_occurrences_iff pattern text hd).mp h
    have hpair : ∀ x ∈ tl, hd < x := by
      have h := occurrences_pairwise_lt pattern text
      rw [hl, List.pairwise_cons] at h
      exact h.1
    simp only [List.head?_cons, Option.some_inj]
    constructor
    · rintro rfl
      refine ⟨hmem_hd, fun earlier hlt hearly => ?_⟩
      rw [← mem_occurrences_iff, hl, List.mem_cons] at hearly
      cases hearly with
      | inl heq => omega
      | inr htl =>
        have hlt' := hpair earlier htl
        omega
    · rintro ⟨hmatch, hmin⟩
      by_contra hne
      rcases lt_trichotomy hd offset with hlt | rfl | hgt
      · exact absurd hmem_hd (hmin hd hlt)
      · exact absurd rfl hne
      · have hoff : offset ∈ tl := by
          rw [← mem_occurrences_iff, hl, List.mem_cons] at hmatch
          cases hmatch with
          | inl heq => exact absurd heq (ne_of_lt hgt)
          | inr htl => exact htl
        have hlt' := hpair offset hoff
        omega

/-- **No first occurrence.** For lists $p$ and $t$ over a type with decidable equality, the list
of occurrences of $p$ in $t$ has no first entry, that is, it is empty, if and only if $p$
matches $t$ at no offset. -/
theorem head?_occurrences_eq_none_iff [DecidableEq α] (pattern text : List α) :
    (occurrences pattern text).head? = none ↔ ∀ offset, ¬MatchAt pattern text offset := by
  cases hl : occurrences pattern text with
  | nil =>
    simp only [List.head?_nil]
    refine iff_of_true trivial fun offset hmatch => ?_
    rw [← mem_occurrences_iff, hl] at hmatch
    exact List.not_mem_nil hmatch
  | cons hd tl =>
    have hsome : MatchAt pattern text hd := by
      have h : hd ∈ occurrences pattern text := by
        rw [hl]
        exact List.mem_cons_self
      exact (mem_occurrences_iff pattern text hd).mp h
    have hnot : ¬∀ offset, ¬MatchAt pattern text offset := fun hall => hall hd hsome
    simp only [List.head?_cons]
    exact iff_of_false (by simp) hnot

end Cslib.Algorithms.Lean.StringMatching

namespace Cslib.Algorithms.Lean.TimeM

open Cslib.Algorithms.Lean.StringMatching

universe u

variable {α : Type u}

/-- **KMP search returns the first occurrence.** For lists $p$ and $t$ over a type with a lawful
Boolean equality and decidable equality, the value returned by KMP search for $p$ in $t$ is the
first entry of the list of occurrences of $p$ in $t$: the least offset at which $p$ occurs in
$t$, or no offset when $p$ does not occur in $t$. For the empty pattern it is the offset $0$. -/
theorem kmpSearch_ret_eq_head?_occurrences [BEq α] [LawfulBEq α] [DecidableEq α]
    (pattern text : List α) :
    (kmpSearch pattern text).ret = (occurrences pattern text).head? := by
  cases h : (kmpSearch pattern text).ret with
  | none =>
      have hnone := (kmpSearch_eq_none_iff pattern text).mp h
      have hhead := (head?_occurrences_eq_none_iff pattern text).mpr hnone
      rw [hhead]
  | some offset =>
      have hsome := (kmpSearch_eq_some_iff pattern text offset).mp h
      have hhead := (head?_occurrences_eq_some_iff pattern text offset).mpr hsome
      rw [hhead]

/-- **KMP search finds the first occurrence within $2|p| + 2|t|$ comparisons.** For lists $p$ and
$t$ over a type with a lawful Boolean equality and decidable equality, KMP search for $p$ in $t$
returns the first entry of the list of occurrences of $p$ in $t$ and makes at most
$2|p| + 2|t|$ symbol comparisons in total, those made while building the prefix table
included. -/
theorem kmpSearch_ret_eq_head?_occurrences_and_time_le [BEq α] [LawfulBEq α] [DecidableEq α]
    (pattern text : List α) :
    (kmpSearch pattern text).ret = (occurrences pattern text).head? ∧
      (kmpSearch pattern text).time ≤ 2 * pattern.length + 2 * text.length := by
  exact ⟨kmpSearch_ret_eq_head?_occurrences pattern text, kmpSearch_time_le pattern text⟩

/-- **Naive matching returns the occurrences.** For lists $p$ and $t$ over a type with a lawful
Boolean equality and decidable equality, the list of shifts reported by the naive matcher on $p$
and $t$ is the list of occurrences of $p$ in $t$. -/
theorem naiveMatches_ret_eq_occurrences [BEq α] [LawfulBEq α] [DecidableEq α]
    (pattern text : List α) :
    (naiveMatches pattern text).ret = occurrences pattern text := by
  rw [eq_occurrences_iff]
  exact ⟨naiveMatches_pairwise pattern text, mem_naiveMatches_iff pattern text⟩

/-- **Rabin–Karp matching returns the occurrences.** For every base $d$, every modulus $q > 0$
and all lists of natural numbers $P$ and $T$, the list of offsets returned by Rabin–Karp matching
of $P$ in $T$ with base $d$ and modulus $q$ is the list of occurrences of $P$ in $T$. -/
theorem rabinKarpMatches_ret_eq_occurrences (d q : Nat) (pattern text : List Nat) (hq : 0 < q) :
    (rabinKarpMatches d q pattern text hq).ret = occurrences pattern text := by
  rw [eq_occurrences_iff]
  exact ⟨rabinKarpMatches_pairwise d q pattern text hq,
    mem_rabinKarpMatches_iff d q pattern text hq⟩

/-- **Boyer–Moore matching returns the occurrences.** For all words $p$ and $t$ over the alphabet
$\{0, \dots, \sigma - 1\}$, the list of offsets returned by the Boyer–Moore matcher with pattern
$p$ and text $t$ is the list of occurrences of $p$ in $t$. -/
theorem boyerMooreMatches_ret_eq_occurrences {σ : Nat} (pattern text : List (Fin σ)) :
    (boyerMooreMatches pattern text).ret = occurrences pattern text := by
  rw [eq_occurrences_iff]
  exact ⟨boyerMooreMatches_pairwise pattern text, mem_boyerMooreMatches_iff pattern text⟩

end Cslib.Algorithms.Lean.TimeM

namespace Cslib.Algorithms.Lean.StringMatching

universe u

variable {α : Type u}

/-- **The finite-automaton matcher returns the occurrences.** For every pattern $P$ and text $T$
over the alphabet $\{0, \dots, A - 1\}$, the list of shifts returned by the finite-automaton
matcher on $P$ and $T$ is the list of occurrences of $P$ in $T$. -/
theorem finiteAutomatonMatches_ret_eq_occurrences {A : Nat} (pattern text : List (Fin A)) :
    (finiteAutomatonMatches pattern text).ret = occurrences pattern text := by
  rw [finiteAutomatonMatches_ret]
  exact Cslib.Algorithms.Lean.TimeM.naiveMatches_ret_eq_occurrences pattern text

/-- **Occurrences read off the Z-array.** Let $p$ and $t$ be lists over a type with a lawful
Boolean equality, and let $Z$ be the Z-array computed by the Z-algorithm on the concatenation
$p t$, a word of length $|p| + |t|$. For every offset $k < |t|$, the pattern $p$ matches $t$ at
$k$ if and only if $|p| \le Z_{|p| + k}$. No separator is placed between $p$ and $t$, so
$Z_{|p| + k}$ may exceed $|p|$. -/
theorem matchAt_iff_length_le_computeZ [BEq α] [LawfulBEq α] (pattern text : List α)
    (offset : Nat) (hoffset : offset < text.length) :
    MatchAt pattern text offset ↔
      pattern.length ≤ (computeZ (n := pattern.length + text.length)
        ((pattern ++ text).toArray.toVector.cast (by simp))).ret[pattern.length + offset] := by
  have hlt : pattern.length + offset < pattern.length + text.length := by omega
  have hlist : (((pattern ++ text).toArray.toVector.cast (by simp)) :
      Vector α (pattern.length + text.length)).toList = pattern ++ text := by
    simp only [Vector.cast_mk, Vector.toList_mk]
  have htake : (pattern ++ text).take pattern.length = pattern := by
    rw [List.take_append_of_le_length (le_refl _), List.take_length]
  have hple : pattern.length ≤ pattern.length + offset := by omega
  have hdrop : (pattern ++ text).drop (pattern.length + offset) = text.drop offset := by
    rw [List.drop_append, List.drop_eq_nil_of_le hple, Nat.add_sub_cancel_left,
      List.nil_append]
  have h := computeZ_prefix_iff
    (((pattern ++ text).toArray.toVector.cast (by simp)) :
      Vector α (pattern.length + text.length))
    ⟨pattern.length + offset, hlt⟩ pattern.length
  rw [hlist, htake, hdrop] at h
  rw [matchAt_iff, List.prefix_iff_eq_take]
  constructor
  · rintro ⟨hle, heq⟩
    have hpref : pattern <+: text.drop offset := List.prefix_iff_eq_take.mpr heq
    have hlen := hpref.length_le
    rw [List.length_drop] at hlen
    have hm : pattern.length ≤ pattern.length + text.length - (pattern.length + offset) := by
      omega
    exact h.mpr ⟨hm, heq⟩
  · intro hz
    rcases h.mp hz with ⟨hm, heq⟩
    have hm2 : pattern.length ≤ pattern.length + text.length - (pattern.length + offset) := hm
    exact ⟨by omega, heq⟩

end Cslib.Algorithms.Lean.StringMatching
