/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.ErdosFuchsPairRepresentations
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open MathlibExt.NumberTheory.ErdosFuchsPairRepresentationsErdosProblem763Wanted
open AdditiveCombinatorics (orderedRepresentationCount)

-- An ordinary client can rule out any proposed bound after any natural starting index.
example (A : Set ℕ) {c : ℝ} (hc : 0 < c) (C : ℝ) (N : ℕ) :
    ∃ n ≥ N, C < |(∑ k ∈ Finset.range (n + 1), (orderedRepresentationCount A k : ℝ)) - c*n| := by
  let err : ℕ → ℝ := fun n ↦
    |(∑ k ∈ Finset.range (n + 1), (orderedRepresentationCount A k : ℝ)) - c*n|
  change ∃ n ≥ N, C < err n
  by_contra! h
  let D : ℝ := max C 0 + ∑ n ∈ Finset.range N, err n
  apply pairRepresentationSumLinear_refuted
  refine ⟨A, c, hc, D, fun n ↦ ?_⟩
  change err n ≤ D
  by_cases hn : n < N
  · have hsum : err n ≤ ∑ j ∈ Finset.range N, err j :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg _) (Finset.mem_range.mpr hn)
    exact hsum.trans (le_add_of_nonneg_left (le_max_right _ _))
  · have hsum : 0 ≤ ∑ j ∈ Finset.range N, err j :=
      Finset.sum_nonneg (fun j _ ↦ abs_nonneg _)
    exact (h n (Nat.le_of_not_gt hn)).trans ((le_max_left _ _).trans (le_add_of_nonneg_right hsum))
