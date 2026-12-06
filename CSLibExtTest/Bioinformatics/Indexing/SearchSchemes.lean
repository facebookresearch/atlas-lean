/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Indexing.SearchSchemes
public meta import CSLibExt.Bioinformatics.Indexing.SearchSchemes
public import Mathlib.Data.Char
public meta import Mathlib.Data.Char

/-!
# Search schemes and the pigeonhole principle: tests

Checked by `decide`: the parts of a split pattern and their start positions; mismatch counts,
past the end of the text included, and their agreement with `HammingLE`; the counterexamples that
show that `k` parts are not enough for `k` errors, for Hamming and for edit distance, and the
edit-distance half of the pigeonhole principle applied to the same text with two parts; an order
without the connectivity property; which searches of the example accept which distributions;
that the example loses its losslessness without its third search, and is no search scheme for
three errors; the orders and bounds of the searches of the pigeonhole strategy. Executed: the
pigeonhole filter on short DNA texts, where the windows that the FM-index hits of the parts
propose contain every occurrence with at most `k` mismatches, and miss one when the pattern is
split into only `k` parts.
-/

namespace Cslib.Bioinformatics.Indexing.SearchSchemes

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.StringMatching
open Cslib.Bioinformatics.Filtering.CircularFragmentFilter

/-! ## Parts of a pattern -/

/-- `acg`, split as `a`, the empty part and `cg`. -/
def acgParts : Fin 3 → List Char := ![['a'], [], ['c', 'g']]

example : pattern acgParts = ['a', 'c', 'g'] := by decide
example : partStart acgParts 0 = 0 ∧ partStart acgParts 1 = 1 ∧ partStart acgParts 2 = 1 := by
  decide

/-! ## Mismatches -/

example : hammingErrors ['c', 'g'] "acgt".toList 1 = 0 := by decide
example : hammingErrors ['c', 'c'] "acgt".toList 1 = 1 := by decide
-- A position past the end of the text counts as a mismatch.
example : hammingErrors ['t', 't'] "acgt".toList 3 = 1 := by decide
example : hammingErrors [] "acgt".toList 7 = 0 := by decide

example : HammingLE 1 (("acgt".toList.drop 1).take 2) ['c', 'c'] :=
  (hammingLE_take_drop_iff (u := ['c', 'c']) (T := "acgt".toList) (q := 1) (by decide)).2
    (by decide)
example : ¬ HammingLE 0 (("acgt".toList.drop 1).take 2) ['c', 'c'] := fun h =>
  absurd ((hammingLE_take_drop_iff (u := ['c', 'c']) (T := "acgt".toList) (q := 1)
    (by decide)).1 h) (by decide)

/-! ## `k` parts are not enough for `k` errors -/

-- Hamming distance, `k = 1`: the text `ac` holds the pattern `ab` with one mismatch at `0`, but
-- the pattern's only part, `ab`, occurs nowhere in it.
example : 0 + (pattern ![['a', 'b']]).length ≤ ['a', 'c'].length ∧
    HammingLE 1 ((['a', 'c'].drop 0).take (pattern ![['a', 'b']]).length)
      (pattern ![['a', 'b']]) ∧
    ¬ ∃ q, MatchAt ['a', 'b'] ['a', 'c'] q := by
  refine ⟨by decide, by decide, ?_⟩
  rw [exists_matchAt_iff_isInfix]
  decide

-- Edit distance, `k = 1`: the text `a` is at edit distance at most one from the pattern `ab`, but
-- the pattern's only part, `ab`, occurs nowhere in it.
example : (editDistance (pattern ![['a', 'b']]) (['a'].extract 0 1)).ret.distance ≤ 1 ∧
    ¬ ∃ q, MatchAt ['a', 'b'] ['a'] q := by
  refine ⟨(editDistance_minimal _ _ [.keep 'a', .delete 'b']
    (by unfold EditScript.Transforms; decide)).trans (by decide), ?_⟩
  rw [exists_matchAt_iff_isInfix]
  decide

-- With two parts `a`, `b` the principle applies: the part `a` occurs in `a`.
example : ∃ i, ∃ pieces : Fin 2 → List Char, pattern pieces = ['a'].extract 0 1 ∧
    pieces i = (![['a'], ['b']] : Fin 2 → List Char) i ∧
    ∑ l, (editDistance ((![['a'], ['b']] : Fin 2 → List Char) l) (pieces l)).ret.distance ≤ 1 ∧
    MatchAt ((![['a'], ['b']] : Fin 2 → List Char) i) ['a'] (0 + partStart pieces i) ∧
    0 + partStart pieces i ∈
      SuffixArrayBWT.occurrences ['a'] ((![['a'], ['b']] : Fin 2 → List Char) i) :=
  ((pigeonhole_principle 1 ![['a'], ['b']] ['a']).2 0 1 (by decide) (by decide)).1
    ((editDistance_minimal _ _ [.keep 'a', .delete 'b']
      (by unfold EditScript.Transforms; decide)).trans (by decide))

/-! ## Searches -/

-- The order `(1, 3, 2)`, numbered from `0`, lacks the connectivity property: after two steps the
-- parts `0` and `2` are matched but not part `1`.
example : ¬ ((Equiv.swap (1 : Fin 3) 2) '' Set.Iic 1).OrdConnected := by
  rw [ordConnected_image_Iic_iff]
  decide

example : exampleSearch₁.Accepts ![0, 1, 1] ∧ ¬ exampleSearch₁.Accepts ![1, 0, 0] := by decide
example : exampleSearch₂.Accepts ![1, 1, 0] ∧ ¬ exampleSearch₂.Accepts ![0, 2, 0] := by decide
-- The distribution `(1, 0, 1)` is accepted by the third search only.
example : exampleSearch₃.Accepts ![1, 0, 1] ∧ ¬ exampleSearch₁.Accepts ![1, 0, 1] ∧
    ¬ exampleSearch₂.Accepts ![1, 0, 1] := by
  decide
-- The lower bound of the third search rejects the distribution without errors.
example : ¬ exampleSearch₃.Accepts ![0, 0, 0] := by decide

-- Without its third search the example misses the distribution `(1, 0, 1)`.
example : ¬ IsSearchScheme 2 ({exampleSearch₁, exampleSearch₂} : Set (Search 3)) := by
  intro h
  obtain ⟨S, hS, hacc⟩ := h ![1, 0, 1] (by decide)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS
  rcases hS with rfl | rfl <;> revert hacc <;> decide

-- The example is no search scheme for three errors: no search accepts `(0, 0, 3)`.
example : ¬ IsSearchScheme 3 exampleScheme := by
  intro h
  obtain ⟨S, hS, hacc⟩ := h ![0, 0, 3] (by decide)
  simp only [exampleScheme, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
  rcases hS with rfl | rfl | rfl <;> revert hacc <;> decide

-- The search of the pigeonhole strategy for two errors that starts with the middle part.
example : (List.finRange 3).map (pigeonholeSearch 2 1).order = [1, 0, 2] := by decide
example : (List.finRange 3).map (pigeonholeSearch 2 1).upper = [0, 2, 2] ∧
    (List.finRange 3).map (pigeonholeSearch 2 1).lower = [0, 0, 0] := by
  decide
example : (List.finRange 4).map (pigeonholeSearch 3 2).order = [2, 1, 0, 3] := by decide

/-! ## The pigeonhole filter on a text -/

/-- The windows of `T` that the exact hits of the parts propose: a position `q` that the FM index
of `T` reports for part `i` proposes the window that starts `partStart parts i` letters earlier,
if it starts in `T`. -/
def candidates {p : ℕ} (parts : Fin p → List Char) (T : List Char) : List ℕ :=
  (List.finRange p).flatMap fun i => (SuffixArrayBWT.occurrences T (parts i)).filterMap fun q =>
    if partStart parts i ≤ q then some (q - partStart parts i) else none

/-- The positions `j` with `j + |P| ≤ |T|` at which `P` has at most `k` mismatches with `T`. -/
def hammingOccurrences (k : ℕ) (P T : List Char) : List ℕ :=
  (List.range (T.length + 1)).filter fun j =>
    decide (j + P.length ≤ T.length) && decide (hammingErrors P T j ≤ k)

/-- `ACGTTGCA`, split into three parts for two mismatches. -/
def dnaParts : Fin 3 → List Char := ![['A', 'C'], ['G', 'T', 'T'], ['G', 'C', 'A']]

/-- A text that holds `ACGTTGCA` with two mismatches at `2` and with one mismatch at `12`; the
part `AC` also occurs at `22`, in a window with four mismatches. -/
def dnaText : List Char := "TTAGGTTGGATTACGTAGCATTACTTTTTT".toList

#guard pattern dnaParts = "ACGTTGCA".toList
#guard hammingOccurrences 2 (pattern dnaParts) dnaText = [2, 12]
#guard (hammingOccurrences 2 (pattern dnaParts) dnaText).all (· ∈ candidates dnaParts dnaText)
-- The filter also proposes the window at `22`, with four mismatches, for the verification to
-- reject.
#guard 22 ∈ candidates dnaParts dnaText ∧ hammingErrors (pattern dnaParts) dnaText 22 = 4

/-- The same pattern split into only two parts. -/
def dnaTwoParts : Fin 2 → List Char := ![['A', 'C', 'G', 'T'], ['T', 'G', 'C', 'A']]

#guard pattern dnaTwoParts = "ACGTTGCA".toList
-- With two parts the window at `2`, with one mismatch in each part, is not proposed.
#guard 2 ∉ candidates dnaTwoParts dnaText

end Cslib.Bioinformatics.Indexing.SearchSchemes
