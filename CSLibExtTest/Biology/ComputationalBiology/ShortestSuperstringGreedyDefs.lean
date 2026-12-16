/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Biology.ComputationalBiology.ShortestSuperstringGreedyDefs

/-!
# Tests for the greedy shortest common superstring definitions

* `overlap` is the source's proper overlap: the self-overlaps of `undergrounder` and `alfalfa`
  are `5` and `4`, the source's examples, and that of `ab` is `0`, where the non-proper
  `Cslib.Bioinformatics.Assembly.StringOverlap.overlap` gives `2`.
* `mergeStr` overlaps `lethal` and `half` along `hal`, giving `lethalf`.
* On the source's example `ate, half, lethal, alpha, alfalfa`, the list is substring-free and
  `lethalphalfalfate` is a common superstring, so its `optLength` is at most `17`; adding `alf`,
  a substring of `half`, breaks substring-freeness.
* `eraseTwo` drops exactly the two positions given.
* A run of GREEDY on `abc, bca, xyx` merges `abc` and `bca` (overlap `2`) into `abca`, then
  `abca` and `xyx` (overlap `0`) into `abcaxyx`; GREEDY may not merge `bca` and `abc` first, and
  it has no result on the empty list.
* A run of MGREEDY from `abc, bca, xyx` merges `abc` and `bca` (overlap `2`) into `abca`, then
  finishes `abca` and `xyx` (self-overlap `1` each); MGREEDY may not finish `abc` first.
-/

namespace CSLibExtTest.Biology.ComputationalBiology.ShortestSuperstringGreedyDefs

open WantedExt.Biology.ComputationalBiology.ShortestSuperstringGreedyWanted

/-- The source's self-overlap of `undergrounder`: `under`, of length `5`. -/
example : overlap "undergrounder".toList "undergrounder".toList = 5 := by decide

/-- The source's self-overlap of `alfalfa`: `alfa`, of length `4`, more than half the string. -/
example : overlap "alfalfa".toList "alfalfa".toList = 4 := by decide

/-- The overlap is proper: `ab` does not overlap itself, while the non-proper overlap of the
assembly library takes the whole string. -/
example : overlap "ab".toList "ab".toList = 0 ∧
    Cslib.Bioinformatics.Assembly.StringOverlap.overlap "ab".toList "ab".toList = 2 := by decide

/-- Overlaps are directional: `ov(lethal, half) = 3` but `ov(half, lethal) = 0`. -/
example : overlap "lethal".toList "half".toList = 3 ∧
    overlap "half".toList "lethal".toList = 0 := by decide

/-- The merge of `lethal` and `half` is `let` followed by `half`. -/
example : mergeStr "lethal".toList "half".toList = "lethalf".toList := by decide

/-- The source's example list, after removing `alf`. -/
def wordsExample : List (List Char) :=
  ["ate".toList, "half".toList, "lethal".toList, "alpha".toList, "alfalfa".toList]

/-- The source's example list is substring-free. -/
example : SubstringFree wordsExample := by
  unfold SubstringFree
  decide

/-- With `alf`, a substring of `half` and of `alfalfa`, the list is not substring-free. -/
example : ¬ SubstringFree ("alf".toList :: wordsExample) := by
  unfold SubstringFree
  decide

/-- `lethalphalfalfate` is a common superstring of the source's example list. -/
theorem isSuperstring_wordsExample : IsSuperstring "lethalphalfalfate".toList wordsExample := by
  unfold IsSuperstring
  decide

/-- So a shortest common superstring of the source's example list has length at most `17`. -/
example : optLength wordsExample ≤ 17 :=
  Nat.sInf_le ⟨_, isSuperstring_wordsExample, rfl⟩

/-- `abca` is not a common superstring of the example list. -/
example : ¬ IsSuperstring "abca".toList wordsExample := by
  unfold IsSuperstring
  decide

/-- `eraseTwo` drops the entries at positions `1` and `3`, in either order. -/
example : eraseTwo [[1], [2], [3], [4]] 1 3 = [[1], [3]] ∧
    eraseTwo [[1], [2], [3], [4]] 3 1 = [[1], [3]] := by decide

/-- A run of GREEDY on `abc, bca, xyx`: the maximum overlap of two distinct strings is
`ov(abc, bca) = 2`, so `abc` and `bca` merge into `abca`; then `abca` and `xyx`, which do not
overlap, merge into `abcaxyx`. -/
example : GreedyReaches ["abc".toList, "bca".toList, "xyx".toList] "abcaxyx".toList :=
  .step _ 0 1 (by decide) (by decide) _ <|
    show GreedyReaches ["abca".toList, "xyx".toList] _ from
    .step _ 0 1 (by decide) (by decide) _ <|
    show GreedyReaches ["abcaxyx".toList] _ from .single _

/-- GREEDY may not merge `bca` and `abc` first: `ov(bca, abc) = 1` is below `ov(abc, bca) = 2`. -/
example : ¬ ∀ i' j' : Fin 3, i' ≠ j' →
    overlap (["abc".toList, "bca".toList, "xyx".toList].get i')
      (["abc".toList, "bca".toList, "xyx".toList].get j') ≤
    overlap (["abc".toList, "bca".toList, "xyx".toList].get 1)
      (["abc".toList, "bca".toList, "xyx".toList].get 0) := by decide

/-- GREEDY has no result on the empty list. -/
example (r : List Char) : ¬ GreedyReaches [] r := by
  intro h
  cases h with
  | step _ i => exact i.elim0

/-- A run of MGREEDY from `abc, bca, xyx`: the maximum overlap is `ov(abc, bca) = 2`, so `abc` and
`bca` merge into `abca`; then every overlap is at most `1`, the self-overlap of `abca` and of
`xyx`, which are finished in turn. -/
example : MGreedyReaches ["abc".toList, "bca".toList, "xyx".toList] []
    ["xyx".toList, "abca".toList] :=
  .mergeStep _ _ 0 1 (by decide) (by decide) _ <|
    show MGreedyReaches ["abca".toList, "xyx".toList] [] _ from
    .finish _ _ 0 (by decide) _ <|
    show MGreedyReaches ["xyx".toList] ["abca".toList] _ from
    .finish _ _ 0 (by decide) _ (.done _)

/-- MGREEDY may not finish `abc` first: its self-overlap `0` is below `ov(abc, bca) = 2`. -/
example : ¬ ∀ i' j' : Fin 3,
    overlap (["abc".toList, "bca".toList, "xyx".toList].get i')
      (["abc".toList, "bca".toList, "xyx".toList].get j') ≤
    overlap (["abc".toList, "bca".toList, "xyx".toList].get 0)
      (["abc".toList, "bca".toList, "xyx".toList].get 0) := by decide

end CSLibExtTest.Biology.ComputationalBiology.ShortestSuperstringGreedyDefs
