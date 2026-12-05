/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.CatalanShiftPolynomial

namespace MetaMathlibExt

open Finset

/-- Compute Catalan weights from central binomial coefficients, independently of the reflection
proof and of Mathlib's recursive Catalan implementation. -/
private def reflectionWeight (k : ℕ) : ℚ :=
  ((2 * (k + 1)).choose (k + 1) : ℚ) / (k + 2) / 2 ^ (2 * k)

-- At degree three and x = 2 the parity matters, and the two independent sums give 117/32.
example : (∑ k ∈ range 4,
    (-1 : ℚ) ^ (3 - k) * ((3 : ℕ).choose k : ℚ) * reflectionWeight k * (1 - 2) ^ (3 - k)) =
    117 / 32 := by
  norm_num [sum_range_succ, reflectionWeight, Nat.choose]

example : (∑ k ∈ range 4,
    (-1 : ℚ) ^ k * ((3 : ℕ).choose k : ℚ) * reflectionWeight k * 2 ^ (3 - k)) =
    117 / 32 := by
  norm_num [sum_range_succ, reflectionWeight, Nat.choose]

example :
    ∑ k ∈ range 4,
        (-1 : ℂ) ^ (3 - k) / 2 ^ (2 * k) * ((3 : ℕ).choose k : ℂ) * (catalan (k + 1) : ℂ) *
          (1 - 2) ^ (3 - k) =
      ∑ k ∈ range 4,
        (-1 : ℂ) ^ k / 2 ^ (2 * k) * ((3 : ℕ).choose k : ℂ) * (catalan (k + 1) : ℂ) *
          2 ^ (3 - k) :=
  sum_catalan_succ_choose_one_sub_pow_symm 3 2

end MetaMathlibExt
