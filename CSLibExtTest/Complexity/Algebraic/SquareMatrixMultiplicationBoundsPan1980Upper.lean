/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBoundsPan1980Upper
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for Pan's bound on the square matrix multiplication exponent

The bound is applied in characteristic zero, in characteristic two (where the binary
`⟨4, 4, 4⟩` decomposition is used) and in characteristic three (where Smirnov's `⟨3, 3, 6⟩`
decomposition is used). The two base decompositions, the rotation and the Kronecker product
are exercised directly, and the bound is shown to improve on Strassen's `log₂ 7`.
-/

namespace Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

open MatrixMultiplicationExponent

/-- Pan's exponent `log₄₈ 47216` lies strictly below Strassen's `log₂ 7`, with `14 / 5` between. -/
private theorem pan_lt_strassen :
    ENNReal.ofReal (Real.log 47216 / Real.log 48) <
      ENNReal.ofReal (Real.log 7 / Real.log 2) := by
  have h₁ : Real.log 47216 / Real.log 48 < 14 / 5 := by
    rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
    have h := Real.log_lt_log (by norm_num) (by norm_num : (47216 : ℝ) ^ 5 < 48 ^ 14)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  have h₂ : (14 / 5 : ℝ) < Real.log 7 / Real.log 2 := by
    rw [lt_div_iff₀ (Real.log_pos (by norm_num))]
    have h := Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) ^ 14 < 7 ^ 5)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (h₁.trans h₂)

-- Characteristic zero.
example : squareMatrixMultiplicationCircuitExponent ℚ ≤
    ENNReal.ofReal (Real.log 47216 / Real.log 48) :=
  pan1980Upper ℚ

-- Characteristic two: the exponent is strictly below Strassen's bound.
example : squareMatrixMultiplicationCircuitExponent (ZMod 2) <
    ENNReal.ofReal (Real.log 7 / Real.log 2) :=
  (pan1980Upper (ZMod 2)).trans_lt pan_lt_strassen

-- Characteristic three: the exponent is strictly below Strassen's bound.
example : squareMatrixMultiplicationCircuitExponent (ZMod 3) <
    ENNReal.ofReal (Real.log 7 / Real.log 2) :=
  (pan1980Upper (ZMod 3)).trans_lt pan_lt_strassen

-- The binary decomposition gives `47` terms for `4 × 4` matrices over the two-element field.
example : HasTrilinearRankAtMost (squareMatrixMultiplicationTensor (ZMod 2) 4) 47 :=
  binary_rank (by decide)

-- Smirnov's decomposition gives `40` terms for `⟨3, 3, 6⟩` over the three-element field.
example : HasTrilinearRankAtMost (matrixMultiplicationTensor (ZMod 3) 3 3 6) 40 :=
  smirnov_rank (by decide)

-- Its symmetrization gives `64000` terms for `54 × 54` matrices over the rationals.
example : HasTrilinearRankAtMost (squareMatrixMultiplicationTensor ℚ 54) 64000 :=
  smirnov_square (by norm_num)

-- Rotating Smirnov's decomposition handles `⟨6, 3, 3⟩`.
example : HasTrilinearRankAtMost (matrixMultiplicationTensor ℚ 6 3 3) 40 :=
  rank_rotate (rank_rotate (smirnov_rank (by norm_num)))

-- The Kronecker square of Strassen's decomposition multiplies `4 × 4` matrices with `49` terms.
example : HasTrilinearRankAtMost (squareMatrixMultiplicationTensor ℚ 4) 49 :=
  rank_kron (squareMatrixMultiplicationTensor_rank_le_seven ℚ)
    (squareMatrixMultiplicationTensor_rank_le_seven ℚ)

end Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted
