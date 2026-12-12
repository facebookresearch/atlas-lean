/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.BoundedFactorizationRank
import Mathlib.Tactic.FinCases

/-!
# Tests for the factorization rank with bounded row norms

* The zero matrix has `rank(0, β) = 0` for `β ≥ 0`, and `rank(0, -1) = ⊤` on a nonempty index:
  no product of norms is negative.
* `rank([2], 1) = ⊤` (no factorization: `2 = u v ≤ |u| |v|`), while `rank([2], 2) = 1`, with
  `[2] = [2] [1]ᵀ`.
* The `2 × 2` identity has `rank(I, 1) = 2`: `I = I Iᵀ` has unit rows, and no factorization has
  fewer columns than the rank `2` of `I`.
-/

@[expose] public section

namespace MathlibExtTest.BoundedFactorizationRankTest

open Matrix

example : boundedFactorizationRank (0 : Matrix (Fin 2) (Fin 3) ℝ) 1 = 0 :=
  boundedFactorizationRank_zero zero_le_one

example : boundedFactorizationRank (0 : Matrix (Fin 1) (Fin 1) ℝ) (-1) = ⊤ :=
  boundedFactorizationRank_eq_top_of_lt_abs (i := 0) (j := 0) (by norm_num)

example : boundedFactorizationRank !![(2 : ℝ)] 1 = ⊤ :=
  boundedFactorizationRank_two_one

theorem boundedFactorizationRank_two_two : boundedFactorizationRank !![(2 : ℝ)] 2 = 1 := by
  refine le_antisymm ?_ ?_
  · have h := boundedFactorizationRank_le (B := !![(2 : ℝ)]) (β := 2) (k := 1) !![(2 : ℝ)]
      !![(1 : ℝ)] (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply])
      fun i j => by
        fin_cases i
        fin_cases j
        simp [EuclideanSpace.norm_eq]
    exact_mod_cast h
  · have hunit : IsUnit !![(2 : ℝ)] := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one_of]
      exact isUnit_iff_ne_zero.mpr two_ne_zero
    have h := rank_le_boundedFactorizationRank !![(2 : ℝ)] 2
    rw [Matrix.rank_of_isUnit _ hunit, Fintype.card_fin] at h
    exact_mod_cast h

theorem boundedFactorizationRank_one_one :
    boundedFactorizationRank (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 2 := by
  refine le_antisymm ?_ ?_
  · have h := boundedFactorizationRank_le (B := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (β := 1) (k := 2)
      1 1 (by simp) fun i j => by
        fin_cases i <;> fin_cases j <;>
          simp [EuclideanSpace.norm_eq, Matrix.one_apply]
    exact_mod_cast h
  · have h := rank_le_boundedFactorizationRank (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
    rw [Matrix.rank_one, Fintype.card_fin] at h
    exact_mod_cast h

-- A larger bound cannot raise the rank: `rank([2], 2) ≤ rank([2], 1)`.
example : boundedFactorizationRank !![(2 : ℝ)] 2 ≤ boundedFactorizationRank !![(2 : ℝ)] 1 :=
  boundedFactorizationRank_anti one_le_two

end MathlibExtTest.BoundedFactorizationRankTest
