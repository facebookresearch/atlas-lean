/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.PrefixMinimumExpectation
import Mathlib.Tactic.NormNum

/-!
# Tests for the prefix-minimum count and its expectation

Descending and repeated entries test strict records. The empty list and a three-element
list pin the harmonic expectation, and the last position tests the zero-based indexing.
-/

open scoped ENNReal
open Cslib.Algorithms.Lean.TimeM (uniformPermutation)

namespace Cslib.Algorithms.Lean.Geometry

example : prefixMinimumCount ([3, 2, 1] : List ℕ) = 3 := by decide +kernel

example : prefixMinimumCount ([3, 1, 1, 2] : List ℕ) = 2 := by decide +kernel

example : prefixMinimumIndicator ([7] : List ℕ) 1 = 0 := by decide +kernel

example : ((uniformPermutation ([] : List ℕ)).expectENN
    (fun ys => (prefixMinimumCount ys : ℝ≥0∞))).toReal = 0 := by
  rw [expected_prefixMinimumCount_uniformPermutation [] (by simp)]
  simp

example : ((uniformPermutation ([3, 1, 2] : List ℕ)).expectENN
    (fun ys => (prefixMinimumCount ys : ℝ≥0∞))).toReal = (11 : ℝ) / 6 := by
  rw [expected_prefixMinimumCount_uniformPermutation _ (by decide : ([3, 1, 2] : List ℕ).Nodup)]
  norm_num [harmonic_succ, harmonic, Finset.sum_range_succ]

example : ((uniformPermutation ([3, 1, 2] : List ℕ)).expectENN
    (fun ys => (prefixMinimumIndicator ys 2 : ℝ≥0∞))).toReal = (1 : ℝ) / 3 := by
  simpa [one_div] using
    (prefixMinimum_probability_uniformPermutation ([3, 1, 2] : List ℕ) (by decide)
      ⟨2, by decide⟩)

end Cslib.Algorithms.Lean.Geometry
