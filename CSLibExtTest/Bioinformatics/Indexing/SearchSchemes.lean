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
three errors; the orders and bounds of the searches of the pigeonhole strategy. Executed: that
backward search reports exactly the occurrences on `banana`, at every position for several
patterns.
-/

namespace Cslib.Bioinformatics.Indexing.SearchSchemes

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.StringMatching
open Cslib.Bioinformatics.Indexing.BWT Cslib.Bioinformatics.Filtering.CircularFragmentFilter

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
    ∃ r, (backwardSearch (bwt ['a']) ((![['a'], ['b']] : Fin 2 → List Char) i)).1 ≤ r ∧
      r < (backwardSearch (bwt ['a']) ((![['a'], ['b']] : Fin 2 → List Char) i)).2 ∧
      (sortedRotations ['a']).getD r 0 = 0 + partStart pieces i :=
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

/-! ## Backward search reports exactly the occurrences -/

/-- Whether backward search for `P` on the transform of `t` returns a row whose rotation starts at
position `q` of `t` (the rows of the interval are below `|t| + 1`). -/
def reports (t P : List Char) (q : ℕ) : Bool :=
  (List.range (t.length + 1)).any fun r =>
    decide ((backwardSearch (bwt t) P).1 ≤ r) && decide (r < (backwardSearch (bwt t) P).2) &&
      (sortedRotations t).getD r 0 == q

#guard ["ana", "a", "na", "ban", "", "x", "banana", "nab"].all fun P =>
  (List.range 9).all fun q =>
    reports "banana".toList P.toList q == decide (MatchAt P.toList "banana".toList q)

-- `ana` occurs in `banana` at `1` and `3`, and the empty word at every position up to `6`.
#guard (List.range 9).filter (reports "banana".toList "ana".toList) = [1, 3]
#guard (List.range 9).filter (reports "banana".toList []) = [0, 1, 2, 3, 4, 5, 6]

end Cslib.Bioinformatics.Indexing.SearchSchemes
