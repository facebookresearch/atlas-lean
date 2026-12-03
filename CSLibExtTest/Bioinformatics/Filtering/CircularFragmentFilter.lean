/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Filtering.CircularFragmentFilter
public meta import CSLibExt.Bioinformatics.Filtering.CircularFragmentFilter

/-!
# Fragment filtering tests

Executed fixtures: the pattern `GGGTCTA` and the text `GATACGATACCTAGGGTGATAGAATAG` of the source's
Examples 2 and 3: the doubled pattern, its factors of length `7` as the rotations, the evenly
spread fragments for `k = 0` and `k = 1`, the exact occurrence of `x^4` at position `10` and the
occurrence of `x^5` with one mismatch at position `11`, and the fragment the filter finds for the
latter; Lemma 2 on three blocks; the cut points of the arrangement for which Lemma 3 fails
(`m = 8`, `k = 3`) next to the evenly spread ones; an empty fragment for `k = m - 2` and none for
`k = m - 3`; the fragment hits summed over all binary texts of length `4`. Closed checks: the
helper lemmas and the main theorem instantiated.
-/

@[expose] public section

open Finset Cslib.Algorithms.Lean.StringMatching
open Cslib.Bioinformatics.Filtering.CircularFragmentFilter

namespace CSLibExtTest.Bioinformatics.Filtering.CircularFragmentFilter

/-- `GGGTCTA`, the pattern of the source's Examples 2 and 3. -/
def x : List Char := "GGGTCTA".toList

/-- `GATACGATACCTAGGGTGATAGAATAG`, the text of the source's Examples 2 and 3. -/
def t : List Char := "GATACGATACCTAGGGTGATAGAATAG".toList

-- The doubled pattern of the source's Example 2, and its factors of length `7` as rotations.
#guard doubledPattern x = "GGGTCTAGGGTCT".toList
#guard (List.range 7).all fun s => ((doubledPattern x).drop s).take 7 == x.rotate s
#guard x.rotate 4 = "CTAGGGT".toList
#guard x.rotate 5 = "TAGGGTC".toList

-- `k = 0`: the cut points `⌊13 i / 4⌋` and the four fragments.
#guard (List.range 5).map (cutPoint 7 0) = [0, 3, 6, 9, 13]
#guard (List.range 4).map (fragment x 0) = ["GGG", "TCT", "AGG", "GTCT"].map String.toList
-- `k = 1`: the cut points `⌊13 i / 6⌋` and the six fragments, of lengths `2` and `3`.
#guard (List.range 7).map (cutPoint 7 1) = [0, 2, 4, 6, 8, 10, 13]
#guard (List.range 6).map (fragment x 1) = ["GG", "GT", "CT", "AG", "GG", "TCT"].map String.toList
-- They partition the doubled pattern.
#guard ((List.range 6).map (fragment x 1)).flatten = doubledPattern x

-- The source's Example 2: `x^4` occurs at position `10` of `t`.
#guard (t.drop 10).take 7 = x.rotate 4
#guard HammingLE 0 ((t.drop 10).take 7) (x.rotate 4)
-- The source's Example 3: `x^5` occurs at position `11` with one mismatch, and not exactly.
#guard HammingLE 1 ((t.drop 11).take 7) (x.rotate 5)
#guard ¬HammingLE 0 ((t.drop 11).take 7) (x.rotate 5)
-- Strings of different lengths are never within any Hamming distance.
#guard ¬HammingLE 5 "AB".toList "ABC".toList
-- The window `[5, 12)` holds the fragments `3` (`[6, 8)`) and `4` (`[8, 10)`); fragment `3`,
-- `AG`, occurs in `t` at position `11 + 6 - 5 = 12`.
#guard #{i ∈ range 6 | 5 ≤ cutPoint 7 1 i ∧ cutPoint 7 1 (i + 1) ≤ 5 + 7} = 2
#guard fragment x 1 3 <+: t.drop (11 + (cutPoint 7 1 3 - 5))

-- Lemma 2 on the three blocks `AB`, `C`, `DE`: `AXCDY` has two mismatches with `ABCDE` and
-- keeps the block `C` at its position `2`.
#guard HammingLE 2 "AXCDY".toList ["AB".toList, "C".toList, "DE".toList].flatten
#guard "C".toList <+: "AXCDY".toList.drop (["AB".toList].flatten.length)
#guard ¬"AB".toList <+: "AXCDY".toList ∧ ¬"DE".toList <+: "AXCDY".toList.drop 3

-- `m = 8`, `k = 3`: the arrangement `2, 2, 2, 2, 2, 1, 1, 1, 1, 1` leaves only three whole
-- fragments in `[1, 9)`, while the evenly spread cut points leave five there, and at least
-- `k + 1 = 4` in every window.
#guard (List.range 11).map (cutPoint 8 3) = [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 15]
#guard #{i ∈ range 10 | 1 ≤ cutPoint 8 3 i ∧ cutPoint 8 3 (i + 1) ≤ 1 + 8} = 5
#guard (List.range 8).all fun s =>
  4 ≤ #{i ∈ range 10 | s ≤ cutPoint 8 3 i ∧ cutPoint 8 3 (i + 1) ≤ s + 8}

-- `m = 3`, `k = 1 = m - 2`: the cut points `⌊5 i / 6⌋` leave the first fragment empty; for
-- `m = 4`, `k = 1 = m - 3` no fragment is empty.
#guard (List.range 7).map (cutPoint 3 1) = [0, 0, 1, 2, 3, 4, 5]
#guard fragment "ABC".toList 1 0 = []
#guard (List.range 6).all fun i => fragment "ABCD".toList 1 i ≠ []

/-- `100` over `Bool`: its doubled pattern `10010` has the fragments `1`, `0`, `0`, `10` for
`k = 0`. -/
def b : List Bool := [true, false, false]

#guard (List.range 4).map (fragment b 0) = [[true], [false], [false], [true, false]]
-- Over all `16` binary texts of length `4`, the fragment hits number
-- `3 * (5 - 1) * 2 ^ 3 + (5 - 2) * 2 ^ 2 = 108`, an average of `6.75`.
#guard ∑ u : Fin 4 → Bool, fragmentHits b 0 (List.ofFn u) = 108
#guard ((∑ u : Fin 4 → Bool, fragmentHits b 0 (List.ofFn u) : ℕ) : ℚ) / 2 ^ 4 =
  ∑ i ∈ range 4, ((4 + 1 - (fragment b 0 i).length : ℕ) : ℚ) / 2 ^ (fragment b 0 i).length
-- The bound `(2k + 4)(n + 1) / σ^⌊(2m-1)/(2k+4)⌋ = 4 * 5 / 2 = 10`.
#guard (108 : ℚ) / 2 ^ 4 ≤ (2 * 0 + 4) * (4 + 1) / 2 ^ ((2 * b.length - 1) / (2 * 0 + 4))

-- The helper lemmas and the main theorem, instantiated.
example : ((doubledPattern x).drop 4).take x.length = x.rotate 4 :=
  take_drop_doubledPattern (by decide)

example : ∃ i < 2 * 1 + 4, 5 ≤ cutPoint x.length 1 i ∧ cutPoint x.length 1 (i + 1) ≤ 5 + x.length ∧
    MatchAt (fragment x 1 i) t (11 + (cutPoint x.length 1 i - 5)) :=
  exists_fragment_matchAt (by decide) 1 (by decide) (by decide) (by decide)

example : ∀ i : ℕ, i < 2 * 1 + 4 → fragment "ABCD".toList 1 i ≠ [] :=
  (forall_fragment_ne_nil_iff "ABCD".toList 1).2 (by decide)

example := fragment_filtering (x := b) (by decide) 0

example := sum_fragmentHits_div_le (x := b) (by decide) 0 4

end CSLibExtTest.Bioinformatics.Filtering.CircularFragmentFilter
