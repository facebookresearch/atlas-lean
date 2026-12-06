/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.OrderedJaccard
import Mathlib.Tactic.NormNum

/-!
# Tests for colinear matchings and the ordered Jaccard index

Concrete positive and negative examples for every definition of
`MathlibExt.Combinatorics.OrderedJaccard`: the index pairs of equal entries, colinearity (a
crossing pair and pairs sharing a coordinate are rejected), colinear matchings, the maximum
colinear matching size (smaller than the number of shared entries when they cross, larger when an
entry repeats), the Jaccard and ordered Jaccard indices, and the two-pointer scan with its step
count.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.OrderedJaccard

open MetaMathlibExt.OrderedJaccard

/-! ### `matchPairs` -/

example : matchPairs [1, 2, 3] [3, 1] = {(0, 1), (2, 0)} := by decide

example : (0, 1) ∈ matchPairs [1, 2, 3] [3, 1] := by decide

example : (1, 0) ∉ matchPairs [1, 2, 3] [3, 1] := by decide

example : (3, 0) ∉ matchPairs [1, 2, 3] [3, 1] := by decide

example : matchPairs ([] : List ℕ) [1, 2] = ∅ := by decide

/-! ### `IsColinear` -/

example : IsColinear {(0, 0), (1, 2), (3, 5)} := by decide

example : IsColinear (∅ : Finset (ℕ × ℕ)) := by decide

-- A crossing pair.
example : ¬ IsColinear {(0, 1), (1, 0)} := by decide

-- Two pairs sharing a first coordinate, then a second coordinate.
example : ¬ IsColinear {(0, 0), (0, 1)} := by decide

example : ¬ IsColinear {(0, 0), (1, 0)} := by decide

/-! ### `IsColinearMatching` -/

example : IsColinearMatching [1, 2] [2, 1] {(0, 1)} := by decide

example : IsColinearMatching [1, 2] [2, 1] ∅ := by decide

-- Colinearity fails.
example : ¬ IsColinearMatching [1, 2] [2, 1] {(0, 1), (1, 0)} := by decide

-- The entries differ.
example : ¬ IsColinearMatching [1, 2] [2, 1] {(0, 0)} := by decide

/-! ### `colinearMatchSize` -/

example : colinearMatchSize [1, 2, 3] [1, 3] = 2 := by decide

-- Crossing shared entries: one of the two shared entries can be matched.
example : colinearMatchSize [1, 2] [2, 1] = 1 := by decide

-- A repeated entry: two colinear matches of the single shared entry.
example : colinearMatchSize [1, 2, 1] [1, 1] = 2 := by decide

example : ([1, 2, 1].toFinset ∩ [1, 1].toFinset).card = 1 := by decide

example : colinearMatchSize ([] : List ℕ) [1] = 0 := by decide

example : colinearMatchSize [1, 2, 3] [4, 5] = 0 := by decide

/-! ### `jaccardIndex` -/

theorem card_inter_12_23 : (({1, 2} : Finset ℕ) ∩ {2, 3}).card = 1 := by decide

theorem card_union_12_23 : (({1, 2} : Finset ℕ) ∪ {2, 3}).card = 3 := by decide

example : jaccardIndex ({1, 2} : Finset ℕ) {2, 3} = 1 / 3 := by
  rw [jaccardIndex, card_inter_12_23, card_union_12_23]
  norm_num

example : jaccardIndex ({1, 2} : Finset ℕ) {2, 3} ≠ 1 / 2 := by
  rw [jaccardIndex, card_inter_12_23, card_union_12_23]
  norm_num

example : jaccardIndex ({1, 2} : Finset ℕ) {1, 2} = 1 := by
  have h : (({1, 2} : Finset ℕ) ∩ {1, 2}).card = 2 := by decide
  have h' : (({1, 2} : Finset ℕ) ∪ {1, 2}).card = 2 := by decide
  rw [jaccardIndex, h, h']
  norm_num

example : jaccardIndex (∅ : Finset ℕ) ∅ = 0 := by simp [jaccardIndex]

/-! ### `orderedJaccard` -/

theorem card_union_12_21 : ([1, 2].toFinset ∪ [2, 1].toFinset).card = 2 := by decide

example : orderedJaccard [1, 2] [2, 1] = 1 / 2 := by
  rw [orderedJaccard, card_union_12_21, show colinearMatchSize [1, 2] [2, 1] = 1 by decide]
  norm_num

-- Crossing shared entries make the ordered index smaller than the Jaccard index.
example : orderedJaccard [1, 2] [2, 1] < jaccardIndex [1, 2].toFinset [2, 1].toFinset := by
  rw [orderedJaccard, jaccardIndex, card_union_12_21,
    show colinearMatchSize [1, 2] [2, 1] = 1 by decide,
    show ([1, 2].toFinset ∩ [2, 1].toFinset).card = 2 by decide]
  norm_num

example : orderedJaccard [1, 2, 3] [1, 3] = 2 / 3 := by
  rw [orderedJaccard, show colinearMatchSize [1, 2, 3] [1, 3] = 2 by decide,
    show ([1, 2, 3].toFinset ∪ [1, 3].toFinset).card = 3 by decide]
  norm_num

example : orderedJaccard ([] : List ℕ) [] = 0 := by simp [orderedJaccard]

/-! ### `scan` and `scanSteps` -/

example : scan [1, 2, 3] [1, 3] = 2 := by simp [scan]

example : scan [1, 2] [2, 1] = 1 := by simp [scan]

example : scan [3, 1] [1, 2, 3] = 1 := by simp [scan]

example : scan [3, 1] [1, 2, 3] ≠ ([3, 1].toFinset ∩ [1, 2, 3].toFinset).card := by
  rw [show ([3, 1].toFinset ∩ [1, 2, 3].toFinset).card = 2 by decide]
  simp [scan]

example : scan ([] : List ℕ) [1] = 0 := by simp [scan]

example : scanSteps [1, 2, 3] [1, 3] = 3 := by simp [scanSteps]

example : scanSteps [3, 1] [1, 2, 3] = 3 := by simp [scanSteps]

-- No shared entry: each step drops a head of `u`.
example : scanSteps [1, 2] [3, 4] = 2 := by simp [scanSteps]

example : scanSteps [1, 2] [3, 4] ≠ 3 := by simp [scanSteps]

example : scanSteps ([] : List ℕ) [1, 2] = 0 := by simp [scanSteps]

/-! ### The main results on concrete lists -/

example : colinearMatchSize [1, 2, 3] [1, 3] = ([1, 2, 3].toFinset ∩ [1, 3].toFinset).card :=
  colinearMatchSize_eq_card_inter (by decide) (by decide)

example : scan [1, 2, 3] [1, 3] = colinearMatchSize [1, 2, 3] [1, 3] :=
  scan_eq_colinearMatchSize (by decide) (by decide) (by decide)

example : orderedJaccard [1, 2] [2, 1] ≤ jaccardIndex [1, 2].toFinset [2, 1].toFinset :=
  orderedJaccard_le_jaccardIndex (by decide) _

end MathlibExtTest.Combinatorics.OrderedJaccard
