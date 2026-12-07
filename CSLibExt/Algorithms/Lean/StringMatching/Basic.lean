/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Infix

/-!
# String-matching semantics

This module defines the shared meaning of a list pattern matching at a zero-based offset.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.StringMatching

universe u

variable {α : Type u}

/-- **Pattern match at an offset.** For lists $p$ (the pattern) and $t$ (the text) over a type
$\alpha$ and a natural number $k$, the pattern $p$ matches the text $t$ at the zero-based offset
$k$ when $k$ is at most the length of $t$ and $p$ is a prefix of the list obtained from $t$ by
dropping its first $k$ entries.

The explicit bound on $k$ excludes offsets beyond the end of the text for an empty pattern. -/
def MatchAt (pattern text : List α) (offset : Nat) : Prop :=
  offset ≤ text.length ∧ pattern <+: text.drop offset

/-- **Characterization of a match at an offset.** For lists $p$ and $t$ and a natural number $k$,
the pattern $p$ matches the text $t$ at the zero-based offset $k$ if and only if $k$ is at most
the length of $t$ and $p$ is a prefix of the list obtained from $t$ by dropping its first $k$
entries. -/
theorem matchAt_iff (pattern text : List α) (offset : Nat) :
    MatchAt pattern text offset ↔ offset ≤ text.length ∧ pattern <+: text.drop offset :=
  Iff.rfl

/-- **A pattern occurs in a text iff it matches at some offset.** For lists $p$ and $t$, there
is an offset $k$ such that the pattern $p$ matches the text $t$ at $k$ if and only if $p$ is an
infix of $t$, that is, $t$ is the concatenation of some list $u$, then $p$, then some list $v$. -/
theorem exists_matchAt_iff_isInfix (pattern text : List α) :
    (∃ offset, MatchAt pattern text offset) ↔ pattern <:+: text := by
  rw [List.infix_iff_prefix_suffix]
  constructor
  · rintro ⟨offset, hoffset, hprefix⟩
    exact ⟨text.drop offset, hprefix, text.drop_suffix offset⟩
  · rintro ⟨suffix, hprefix, ⟨head, rfl⟩⟩
    refine ⟨head.length, ?_, ?_⟩
    · simp
    · simpa using hprefix

-- A match at an offset ends where the pattern does: `pattern` matches `text` at `offset` iff it
-- fits, `offset + |pattern| ≤ |text|`, and the first `offset + |pattern|` entries of `text` end
-- with `pattern`.
theorem matchAt_iff_suffix_take (pattern text : List α) (offset : Nat) :
    MatchAt pattern text offset ↔
      offset + pattern.length ≤ text.length ∧
        pattern <:+ text.take (offset + pattern.length) := by
  constructor
  · rintro ⟨hoffset, hp⟩
    have hl := hp.length_le
    simp only [List.length_drop] at hl
    refine ⟨by omega, ?_⟩
    rw [List.take_add, ← List.prefix_iff_eq_take.mp hp]
    exact List.suffix_append _ _
  · rintro ⟨hend, hs⟩
    have he := List.suffix_iff_eq_drop.mp hs
    have hl : (text.take (offset + pattern.length)).length = offset + pattern.length := by
      simp [List.length_take, Nat.min_eq_left hend]
    rw [hl, Nat.add_sub_cancel_right, List.drop_take, Nat.add_sub_cancel_left] at he
    exact ⟨by omega, List.prefix_iff_eq_take.mpr he⟩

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
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.1, h⟩⟩

end Cslib.Algorithms.Lean.StringMatching
