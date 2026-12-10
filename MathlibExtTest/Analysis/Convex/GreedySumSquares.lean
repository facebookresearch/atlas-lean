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

At `y = 5/2`, `⌊y⌋ + {y}² = 9/4`, which the identities give from `{5/2} (1 - {5/2}) = 1/4`, and
which lies below `5/2` and `25/4`; at `y = 1/2` and `y = 1`, `⌊y⌋ + {y}² = y²`.

Three reals in `[0, 1]` with sum `5/2` have squared sum at most `⌊5/2⌋ + {5/2}² = 9/4`, which
`(1, 1, 1/2)` attains. The reals `2^-(i+1)`, `i ∈ ℕ`, lie in `[0, 1/2]` and sum to `1`, so their
squares sum to at most `(1/2)² (⌊2⌋ + {2}²) = 1/2`. -/

namespace MathlibExtTest.Analysis.Convex.GreedySumSquares

/-- `⌊5/2⌋ = 2` and `{5/2} = 1/2`. -/
lemma floor_fract_five_halves : ⌊(5 / 2 : ℝ)⌋ = 2 ∧ Int.fract (5 / 2 : ℝ) = 1 / 2 := by
  have h : ⌊(5 / 2 : ℝ)⌋ = 2 := by norm_num [Int.floor_eq_iff]
  exact ⟨h, by rw [Int.fract, h]; norm_num⟩

/-- `{1/2} = 1/2`. -/
lemma fract_half : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩

/-- `{5/2} (1 - {5/2}) = {1/2} (1 - {1/2}) = 1/4`, from `5/2 = 3 - 1/2`. -/
lemma fract_mul_five_halves : Int.fract (5 / 2 : ℝ) * (1 - Int.fract (5 / 2 : ℝ)) = 1 / 4 := by
  have h := Int.fract_intCast_sub_mul_one_sub_fract 3 (1 / 2 : ℝ)
  rw [show ((3 : ℤ) : ℝ) - 1 / 2 = 5 / 2 by norm_num, fract_half] at h
  rw [h]
  norm_num

/-- The product `{y} (1 - {y})` is nonnegative, here at `y = 5/2`. -/
example : 0 ≤ Int.fract (5 / 2 : ℝ) * (1 - Int.fract (5 / 2 : ℝ)) :=
  Int.fract_mul_one_sub_fract_nonneg _

/-- `⌊5/2⌋ + {5/2}² = 5/2 - 1/4 = 9/4`, by the difference form. -/
example : (⌊(5 / 2 : ℝ)⌋ : ℝ) + Int.fract (5 / 2 : ℝ) ^ 2 = 9 / 4 := by
  rw [floor_add_fract_sq_eq_sub, fract_mul_five_halves]
  norm_num

/-- `⌊5/2⌋ + {5/2}² = 3 - 1/2 - {1/2} (1 - {1/2}) = 9/4`, by the form at `3 - 1/2`. -/
example : (⌊(5 / 2 : ℝ)⌋ : ℝ) + Int.fract (5 / 2 : ℝ) ^ 2 = 9 / 4 := by
  have h := floor_add_fract_sq_intCast_sub 3 (1 / 2 : ℝ)
  rw [show ((3 : ℤ) : ℝ) - 1 / 2 = 5 / 2 by norm_num, fract_half] at h
  rw [h]
  norm_num

/-- `⌊5/2⌋ + {5/2}² = 9/4` lies below `5/2` and below `(5/2)² = 25/4`. -/
example : (⌊(5 / 2 : ℝ)⌋ : ℝ) + Int.fract (5 / 2 : ℝ) ^ 2 ≤ 5 / 2 ∧
    (⌊(5 / 2 : ℝ)⌋ : ℝ) + Int.fract (5 / 2 : ℝ) ^ 2 < (5 / 2) ^ 2 :=
  ⟨floor_add_fract_sq_le_self _, floor_add_fract_sq_lt_sq (by norm_num)⟩

/-- At `y = 1/2`, `⌊y⌋ + {y}² ≤ y²` holds with equality. -/
example : (⌊(1 / 2 : ℝ)⌋ : ℝ) + Int.fract (1 / 2 : ℝ) ^ 2 ≤ (1 / 2) ^ 2 ∧
    (⌊(1 / 2 : ℝ)⌋ : ℝ) + Int.fract (1 / 2 : ℝ) ^ 2 = (1 / 2) ^ 2 := by
  refine ⟨floor_add_fract_sq_le_sq (by norm_num), ?_⟩
  rw [fract_half, show ⌊(1 / 2 : ℝ)⌋ = 0 by norm_num [Int.floor_eq_iff]]
  norm_num

/-- At `y = 1`, `⌊y⌋ + {y}² = y²`, so the strict bound needs `y > 1`. -/
example : (⌊(1 : ℝ)⌋ : ℝ) + Int.fract (1 : ℝ) ^ 2 = 1 ^ 2 := by
  norm_num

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
