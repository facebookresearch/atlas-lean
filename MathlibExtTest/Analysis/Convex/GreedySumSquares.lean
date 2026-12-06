/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.GreedySumSquares
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.NormNum

/-! # Tests for the greedy bound on sums of squares

Three reals in `[0, 1]` with sum `5/2` have squared sum at most `⌊5/2⌋ + {5/2}² = 9/4`, which
`(1, 1, 1/2)` attains. The reals `2^-(i+1)`, `i ∈ ℕ`, lie in `[0, 1/2]` and sum to `1`, so their
squares sum to at most `(1/2)² (⌊2⌋ + {2}²) = 1/2`. -/

namespace MathlibExtTest.Analysis.Convex.GreedySumSquares

/-- `⌊5/2⌋ = 2` and `{5/2} = 1/2`. -/
lemma floor_fract_five_halves : ⌊(5 / 2 : ℝ)⌋ = 2 ∧ Int.fract (5 / 2 : ℝ) = 1 / 2 := by
  have h : ⌊(5 / 2 : ℝ)⌋ = 2 := by norm_num [Int.floor_eq_iff]
  exact ⟨h, by rw [Int.fract, h]; norm_num⟩

/-- Three reals in `[0, 1]` with sum `5/2` have squared sum at most `9/4`. -/
example (x : Fin 3 → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 1) (hsum : ∑ i, x i = 5 / 2) :
    ∑ i, x i ^ 2 ≤ 9 / 4 := by
  have h := Finset.sum_sq_le_sq_mul_floor_add_fract_sq (s := Finset.univ) one_pos fun i _ => hx i
  rw [hsum, div_one, floor_fract_five_halves.1, floor_fract_five_halves.2] at h
  norm_num at h
  exact h

/-- `(1, 1, 1/2)` attains the bound `9/4`. -/
example : ∑ i, ![(1 : ℝ), 1, 1 / 2] i ^ 2 = 9 / 4 := by
  norm_num [Fin.sum_univ_three]

/-- The reals `2^-(i+1)`, `i ∈ ℕ`, in `[0, 1/2]` with sum `1`, have squared sum at most `1/2`. -/
example : ∑' i : ℕ, ((1 / 2 : ℝ) ^ (i + 1)) ^ 2 ≤ 1 / 2 := by
  have hx : ∀ i : ℕ, (1 / 2 : ℝ) ^ (i + 1) ∈ Set.Icc 0 (1 / 2) := fun i =>
    ⟨by positivity, by
      simpa using pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        (by omega : 1 ≤ i + 1)⟩
  have hs : Summable fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1) := by
    simpa [pow_succ] using summable_geometric_two.mul_right (2⁻¹ : ℝ)
  have hsum : ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) = 1 := by
    simp_rw [pow_succ, tsum_mul_right, tsum_geometric_two]
    norm_num
  have h := tsum_sq_le_sq_mul_floor_add_fract_sq (by norm_num : (0 : ℝ) < 1 / 2) hx hs
  rw [hsum, show (1 : ℝ) / (1 / 2) = 2 by norm_num] at h
  norm_num at h
  exact h

/-- Monotonicity from `y = 1/2` to `y = 3/2`, where `⌊y⌋ + {y}²` is `1/4` and `5/4`. -/
example : (⌊(1 / 2 : ℝ)⌋ : ℝ) + Int.fract (1 / 2 : ℝ) ^ 2 ≤
    (⌊(3 / 2 : ℝ)⌋ : ℝ) + Int.fract (3 / 2 : ℝ) ^ 2 :=
  monotone_floor_add_fract_sq (by norm_num)

/-- Approaching `1` from below, `⌊y⌋ + {y}²` tends to its value `1` at `1`. -/
example : Filter.Tendsto (fun y : ℝ => (⌊y⌋ : ℝ) + Int.fract y ^ 2) (nhdsWithin 1 (Set.Iio 1))
    (nhds 1) := by
  have h := (continuous_floor_add_fract_sq.tendsto 1).mono_left
    (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
  simpa using h

end MathlibExtTest.Analysis.Convex.GreedySumSquares
