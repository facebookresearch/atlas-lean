/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.ErdosProblem194
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-!
# Tests for Erdős Problem 194

The refutation supplies an ordering that blocks the nonconstant progression starting at one
with difference two, in both list orientations and both order directions. Under the usual
real order, the lists `[1, 3, 5]` and `[5, 3, 1]` demonstrate the two progression orientations
and the two order directions.
-/

namespace MathlibExtTest.Combinatorics.ErdosProblem194

open MathlibExt.Combinatorics.ErdosProblem194Wanted

example : ∃ k ≥ 3, ∃ r : ℝ → ℝ → Prop, IsStrictTotalOrder ℝ r ∧
    ¬ ((List.range k).map (fun n ↦ (1 : ℝ) + n • (2 : ℝ))).Pairwise r ∧
    ¬ ((List.range k).map (fun n ↦ (1 : ℝ) + n • (2 : ℝ))).Pairwise (flip r) ∧
    ¬ ((List.range k).reverse.map (fun n ↦ (1 : ℝ) + n • (2 : ℝ))).Pairwise r ∧
    ¬ ((List.range k).reverse.map (fun n ↦ (1 : ℝ) + n • (2 : ℝ))).Pairwise
      (flip r) := by
  have h := conjecture_refuted
  unfold conjecture at h
  push Not at h
  obtain ⟨k, hk, r, hr, h⟩ := h
  have hf := h ((List.range k).map (fun n ↦ (1 : ℝ) + n • (2 : ℝ)))
    ⟨1, 2, Or.inl rfl⟩
  have hb := h ((List.range k).reverse.map (fun n ↦ (1 : ℝ) + n • (2 : ℝ)))
    ⟨1, 2, Or.inr rfl⟩
  exact ⟨k, hk, r, hr, hf.1, hf.2, hb.1, hb.2⟩

example : ([1, 3, 5] : List ℝ).IsAPOfLength 3 ∧
    ([1, 3, 5] : List ℝ).Pairwise (· < ·) := by
  refine ⟨⟨1, 2, Or.inl ?_⟩, ?_⟩
  · norm_num [List.range_succ]
  · norm_num [List.pairwise_cons]

example : ([5, 3, 1] : List ℝ).IsAPOfLength 3 ∧
    ([5, 3, 1] : List ℝ).Pairwise (flip (· < ·)) := by
  refine ⟨⟨1, 2, Or.inr ?_⟩, ?_⟩
  · norm_num [List.range_succ]
  · norm_num [List.pairwise_cons, flip]

end MathlibExtTest.Combinatorics.ErdosProblem194
