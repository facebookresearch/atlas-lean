/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.BigOperators.SumAntidiagonalMul
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-! Tests for the sums of products over an antidiagonal: `0 · 3 + 1 · 2 + 2 · 1 + 3 · 0 = 4`,
and the sum vanishes for `n = 1`. -/

@[expose] public section

open Finset

namespace MathlibExtTest.Algebra.BigOperators.SumAntidiagonalMul

/-- `∑ (i, j) with i + j = 3, i j = 4 = (27 - 3) / 6`. -/
example : ∑ p ∈ antidiagonal (3 : ℕ), (p.1 : ℚ) * p.2 = 4 := by
  rw [Finset.Nat.sum_antidiagonal_natCast_mul]
  norm_num

/-- For `n = 1` the only pairs are `(0, 1)` and `(1, 0)`, and the sum is `0`. -/
example : ∑ p ∈ antidiagonal (1 : ℕ), (p.1 : ℝ) * p.2 = 0 := by
  rw [Finset.Nat.sum_antidiagonal_natCast_mul]
  norm_num

end MathlibExtTest.Algebra.BigOperators.SumAntidiagonalMul
