/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.PowerSumMatrixBinomialRatio
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

namespace MathlibExt.LinearAlgebra.PowerSumMatrixWanted

-- Check the two sides separately at k = 1: just the r = 0 coefficient, and the triangular sum.
private theorem coefficient_one :
    (∑ r ∈ Finset.range (1 / 2 + 1),
      (-1 : ℝ) ^ r / (((1 - r : ℕ) : ℝ) * (2 * r + 1)) *
        ((Nat.choose (1 - r) r : ℝ) / (Nat.choose (2 * r) r : ℝ))) = 1 := by
  norm_num [Finset.sum_range_succ]

private theorem triangular_sum (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ 1 = (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n) _, ih, Nat.cast_succ, pow_one]
    ring

-- Without the theorem under test, the normalized expression is n / (n + 1).
example : Tendsto (fun n : ℕ =>
    (∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ 1) /
      ((1 : ℝ) * ((n : ℝ) + 1) ^ (1 + 1 : ℕ) / 2 *
        ∑ r ∈ Finset.range (1 / 2 + 1),
          (-1 : ℝ) ^ r / (((1 - r : ℕ) : ℝ) * (2 * r + 1)) *
            ((Nat.choose (1 - r) r : ℝ) / (Nat.choose (2 * r) r : ℝ)))) atTop (𝓝 1) := by
  refine (tendsto_natCast_div_add_atTop (1 : ℝ)).congr fun n => ?_
  rw [coefficient_one, triangular_sum]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

example : Asymptotics.IsEquivalent atTop
    (fun n : ℕ => ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ 1)
    (fun n : ℕ => ((n : ℝ) + 1) ^ (2 : ℕ) / 2) := by
  simpa only [coefficient_one, Nat.cast_one, one_mul, mul_one, one_add_one_eq_two] using
    sum_pow_isEquivalent 1 le_rfl

end MathlibExt.LinearAlgebra.PowerSumMatrixWanted
