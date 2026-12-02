/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.StringMatching.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Find

/-!
# Shortest common superstrings collapse long repeats

A common superstring of a finite set `S` of strings (reads) is a string of which every read is a
contiguous substring (`List.IsInfix`), and a shortest common superstring of `S` is a common
superstring of `S` that no common superstring of `S` is shorter than. A string `r` occurs in `g` at
location `k` when it matches `g` at offset `k` (`Cslib.Algorithms.Lean.StringMatching.MatchAt`):
`k ≤ |g|`, and `r` is a prefix of what remains of `g` once its first `k` letters are dropped.

## Main results

* `isShortestCommonSuperstring_collapses_long_repeats`: let `S` be a finite set of reads, each of
  length `ℓ`.
  1. No string `r` with `|r| > 2ℓ - 2` occurs at two different locations of a shortest common
     superstring of `S`: it contains no repeat longer than `2ℓ - 2`.
  2. If every read is a substring of a string `g₀`, such as a genome the reads were sequenced from,
     in which some string `r` with `|r| > 2ℓ - 2` occurs at two different locations, then every
     shortest common superstring of `S` is strictly shorter than `g₀`.

  The bound `2ℓ - 2` is compared in `ℤ`, so for `ℓ = 0` both clauses cover every string `r`, the
  empty one included.

## Implementation notes

The proof is the source's: for `ℓ ≥ 1`, when `r = x y z`, with `|x| = |z| = ℓ - 1` and `|y| ≥ 1`,
occurs in a common superstring `g` at locations `i < j`, deleting the `y` of the occurrence at `j`
leaves a shorter common superstring (for `ℓ = 0` every read is empty, and the empty string is a
shorter common superstring). A read overlapping the deleted `y` lies within that occurrence of `r`,
as the window of `r` of length `ℓ` at some offset `o`. The source then reads it off the occurrence
at `i`, which the deletion leaves whole when the two occurrences do not overlap. In general `r` has
period `d = j - i` when `d < |r|`, so the same window occurs in `r` at an offset `o' ≤ o` with
`o' < d`, and the copy of it in the occurrence at `i` ends before the deleted `y`.

## References

* P. Medvedev, *Modeling Biological Problems in Computer Science: A Case Study in Genome Assembly*,
  arXiv:1706.05429v2 (2018): Problem 2 (Section 2) and Problem 3 (Section 4) for common and
  shortest common superstrings, and Section 6, Theorem 1 and its proof.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.SuperstringRepeats

open Cslib.Algorithms.Lean.StringMatching (MatchAt)

variable {α : Type*}

-- `g` is a common superstring of the reads `S`: every read is a contiguous substring of `g`.
def IsCommonSuperstring (S : Finset (List α)) (g : List α) : Prop :=
  ∀ s ∈ S, s <:+: g

-- `g` is a shortest common superstring of `S`: a common superstring of `S` that is no longer than
-- any common superstring of `S`.
def IsShortestCommonSuperstring (S : Finset (List α)) (g : List α) : Prop :=
  IsCommonSuperstring S g ∧ ∀ g', IsCommonSuperstring S g' → g.length ≤ g'.length

instance [DecidableEq α] (S : Finset (List α)) (g : List α) :
    Decidable (IsCommonSuperstring S g) :=
  inferInstanceAs (Decidable (∀ s ∈ S, s <:+: g))

-- Every finite set of reads has a shortest common superstring.
theorem exists_isShortestCommonSuperstring (S : Finset (List α)) :
    ∃ g, IsShortestCommonSuperstring S g := by
  classical
  have hex : ∃ n, ∃ g : List α, IsCommonSuperstring S g ∧ g.length = n :=
    ⟨_, S.toList.flatten, fun s hs => List.infix_of_mem_flatten (Finset.mem_toList.mpr hs), rfl⟩
  obtain ⟨g, hg, hlen⟩ := Nat.find_spec hex
  exact ⟨g, hg, fun g' hg' => hlen ▸ Nat.find_min' hex ⟨g', hg', rfl⟩⟩

/- `s <:+: g` exactly when `g` reads `s` from some position `t` on. -/
private theorem infix_iff_exists_getElem? {s g : List α} :
    s <:+: g ↔ ∃ t, t + s.length ≤ g.length ∧ ∀ m < s.length, g[t + m]? = s[m]? := by
  rw [List.infix_iff_getElem?]
  constructor
  · rintro ⟨k, hk, h⟩
    exact ⟨k, by omega, fun m hm => by rw [Nat.add_comm, h m hm, List.getElem?_eq_getElem hm]⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, by omega, fun m hm => by rw [Nat.add_comm, h m hm, List.getElem?_eq_getElem hm]⟩

/- A match of `r` in `g` at offset `k` reads `r` off `g` from position `k` on. -/
private theorem getElem?_of_matchAt {r g : List α} {k : ℕ} (h : MatchAt r g k) :
    k + r.length ≤ g.length ∧ ∀ m < r.length, g[k + m]? = r[m]? := by
  obtain ⟨hk, hp⟩ := h
  have hlen := hp.length_le
  rw [List.length_drop] at hlen
  refine ⟨by omega, fun m hm => ?_⟩
  rw [← List.getElem?_drop, List.prefix_iff_getElem?.mp hp m hm, List.getElem?_eq_getElem hm]

/- The positions of `g` with those from `a` to `b - 1` deleted, below `a`. -/
private theorem getElem?_take_append_drop_of_lt {g : List α} {a b p : ℕ} (ha : a ≤ g.length)
    (hp : p < a) : (g.take a ++ g.drop b)[p]? = g[p]? := by
  rw [List.getElem?_append_left (by rw [List.length_take_of_le ha]; omega),
    List.getElem?_take_of_lt hp]

/- The positions of `g` with those from `a` to `b - 1` deleted, from `a` on. -/
private theorem getElem?_take_append_drop_of_le {g : List α} {a b p : ℕ} (ha : a ≤ g.length)
    (hp : a ≤ p) : (g.take a ++ g.drop b)[p]? = g[b + (p - a)]? := by
  rw [List.getElem?_append_right (by rw [List.length_take_of_le ha]; omega),
    List.length_take_of_le ha, List.getElem?_drop]

/- A string with period `d > 0` has each of its windows at an offset below `d` as well. -/
private theorem exists_offset_lt {r : List α} {d : ℕ} (hd : 0 < d)
    (hper : ∀ p, p + d < r.length → r[p + d]? = r[p]?) (o : ℕ) :
    ∃ o' < d, o' ≤ o ∧ ∀ q, o + q < r.length → r[o + q]? = r[o' + q]? := by
  induction o using Nat.strong_induction_on with
  | _ o ih =>
    by_cases ho : o < d
    · exact ⟨o, ho, le_rfl, fun _ _ => rfl⟩
    · obtain ⟨o', ho', hle, h⟩ := ih (o - d) (by omega)
      refine ⟨o', ho', by omega, fun q hq => ?_⟩
      rw [← h q (by omega), ← hper (o - d + q) (by omega)]
      congr 1
      omega

/- Deleting the `y` of `r = x y z`, `|x| = |z| = ℓ - 1`, from the later of two occurrences of `r`
in a common superstring of reads of length `ℓ ≥ 1` leaves a shorter common superstring. -/
private theorem exists_shorter_of_lt {S : Finset (List α)} {ℓ : ℕ}
    (hS : ∀ s ∈ S, s.length = ℓ) {g r : List α} (hg : IsCommonSuperstring S g) (hℓ : 0 < ℓ)
    (hr : 2 * ℓ ≤ r.length + 1) {i j : ℕ} (hij : i < j) (hi : MatchAt r g i)
    (hj : MatchAt r g j) : ∃ g', IsCommonSuperstring S g' ∧ g'.length < g.length := by
  obtain ⟨hi₁, hi₂⟩ := getElem?_of_matchAt hi
  obtain ⟨hj₁, hj₂⟩ := getElem?_of_matchAt hj
  -- `r` has period `j - i`.
  have hper : ∀ p, p + (j - i) < r.length → r[p + (j - i)]? = r[p]? := by
    intro p hp
    rw [← hi₂ (p + (j - i)) hp, ← hj₂ p (by omega)]
    congr 1
    omega
  -- Delete the positions from `j + ℓ - 1` to `j + |r| - ℓ`: the `y` of the occurrence at `j`.
  have ha : j + ℓ - 1 ≤ g.length := by omega
  have hlen : (g.take (j + ℓ - 1) ++ g.drop (j + r.length + 1 - ℓ)).length =
      j + ℓ - 1 + (g.length - (j + r.length + 1 - ℓ)) := by
    rw [List.length_append, List.length_take_of_le ha, List.length_drop]
  refine ⟨g.take (j + ℓ - 1) ++ g.drop (j + r.length + 1 - ℓ), fun s hs => ?_, by omega⟩
  obtain ⟨t, ht, hts⟩ := infix_iff_exists_getElem?.mp (hg s hs)
  rw [hS s hs] at ht hts
  rw [infix_iff_exists_getElem?, hS s hs, hlen]
  by_cases h₁ : t < j
  · -- The read ends before the deleted part.
    refine ⟨t, by omega, fun m hm => ?_⟩
    rw [getElem?_take_append_drop_of_lt ha (by omega), hts m hm]
  by_cases h₂ : j + r.length + 1 - ℓ ≤ t
  · -- The read starts after the deleted part.
    refine ⟨t - (r.length + 2 - 2 * ℓ), by omega, fun m hm => ?_⟩
    rw [getElem?_take_append_drop_of_le ha (by omega), ← hts m hm]
    congr 1
    omega
  -- The read lies within the occurrence at `j`, as the window of `r` at offset `t - j`; the same
  -- window occurs in `r` at an offset `o' < j - i`, which the occurrence at `i` keeps.
  obtain ⟨o', ho', hle, ho⟩ := exists_offset_lt (by omega) hper (t - j)
  refine ⟨i + o', by omega, fun m hm => ?_⟩
  rw [getElem?_take_append_drop_of_lt ha (by omega), Nat.add_assoc, hi₂ (o' + m) (by omega),
    ← ho m (by omega), ← hj₂ (t - j + m) (by omega), ← hts m hm]
  congr 1
  omega

/- A common superstring of reads of length `ℓ` in which a string `r` with `|r| > 2ℓ - 2` occurs at
two different locations is not shortest. -/
private theorem exists_shorter {S : Finset (List α)} {ℓ : ℕ} (hS : ∀ s ∈ S, s.length = ℓ)
    {g r : List α} (hg : IsCommonSuperstring S g) (hr : 2 * (ℓ : ℤ) - 2 < r.length) {i j : ℕ}
    (hij : i ≠ j) (hi : MatchAt r g i) (hj : MatchAt r g j) :
    ∃ g', IsCommonSuperstring S g' ∧ g'.length < g.length := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · -- Every read is empty, so the empty string is a common superstring, and `g` is not empty.
    have hi₁ := (getElem?_of_matchAt hi).1
    have hj₁ := (getElem?_of_matchAt hj).1
    refine ⟨[], fun s hs => ?_, by rw [List.length_nil]; omega⟩
    obtain rfl := List.eq_nil_of_length_eq_zero (hS s hs)
    exact List.nil_infix
  · rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact exists_shorter_of_lt hS hg hℓ (by omega) h hi hj
    · exact exists_shorter_of_lt hS hg hℓ (by omega) h hj hi

/-- **Shortest common superstrings collapse long repeats.** Let `S` be a finite set of reads, each
of length `ℓ`; a common superstring of `S` is a string of which every read is a contiguous
substring, and a shortest one is a common superstring of `S` that no common superstring of `S` is
shorter than.

1. If `g` is a shortest common superstring of `S`, then no string `r` with `|r| > 2ℓ - 2` occurs in
   `g` at two different locations, that is, matches `g` at two different offsets (`MatchAt`): `g`
   contains no repeat longer than `2ℓ - 2`.
2. Consequently, if every read is a substring of a string `g₀` in which some string `r` with
   `|r| > 2ℓ - 2` occurs at two different locations, then every shortest common superstring of `S`
   is strictly shorter than `g₀`.

The bound `2ℓ - 2` is compared in `ℤ`, so for `ℓ = 0` both clauses cover every string `r`, the
empty one included.

Source: P. Medvedev, "Modeling Biological Problems in Computer Science: A Case Study in Genome
Assembly", arXiv:1706.05429v2 (2018), Section 6, Theorem 1 and its proof. -/
theorem isShortestCommonSuperstring_collapses_long_repeats {S : Finset (List α)} {ℓ : ℕ}
    (hS : ∀ s ∈ S, s.length = ℓ) :
    (∀ g, IsShortestCommonSuperstring S g → ∀ r : List α, 2 * (ℓ : ℤ) - 2 < r.length →
      ¬∃ i j, i ≠ j ∧ MatchAt r g i ∧ MatchAt r g j) ∧
    (∀ g₀ r : List α, IsCommonSuperstring S g₀ → 2 * (ℓ : ℤ) - 2 < r.length →
      (∃ i j, i ≠ j ∧ MatchAt r g₀ i ∧ MatchAt r g₀ j) →
      ∀ g, IsShortestCommonSuperstring S g → g.length < g₀.length) := by
  refine ⟨fun g hg r hr ⟨i, j, hij, hi, hj⟩ => ?_, fun g₀ r hg₀ hr ⟨i, j, hij, hi, hj⟩ g hg => ?_⟩
  · obtain ⟨g', hg', hlt⟩ := exists_shorter hS hg.1 hr hij hi hj
    exact absurd (hg.2 g' hg') (by omega)
  · obtain ⟨g', hg', hlt⟩ := exists_shorter hS hg₀ hr hij hi hj
    exact lt_of_le_of_lt (hg.2 g' hg') hlt

end Cslib.Bioinformatics.Assembly.SuperstringRepeats
