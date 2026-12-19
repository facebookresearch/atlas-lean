/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HermiteKernelTwoDegrees
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis Finset
open scoped BigOperators

open Polynomial

example (m : ℕ) (x : ℝ) :
    0 < deriv (fun z : ℝ => aeval z (hermite (m+1))) x * aeval x (hermite m) -
      deriv (fun z : ℝ => aeval z (hermite m)) x * aeval x (hermite (m+1)) := by
  have h := hermite_kernel_two_degrees m x
  have pos := lt_of_lt_of_le zero_lt_one h.2.2
  rw [h.2.1] at pos
  rw [div_eq_mul_inv] at pos
  exact pos_of_mul_pos_left pos (by positivity)

-- Degree zero, diagonal branch: the derivative form gives `K₀(y,y) = 1`.
example (y : ℝ) :
    (deriv (fun z : ℝ => aeval z (hermite 1)) y * aeval y (hermite 0) -
      deriv (fun z : ℝ => aeval z (hermite 0)) y * aeval y (hermite 1)) /
      (Nat.factorial 0 : ℝ) = 1 := by
  rw [← (hermite_kernel_two_degrees 0 y).2.1]; simp

-- Degree two, off-diagonal branch through the first conjunct: `(2 - 4) K₂(2,4) = -63`.
example : (2 - 4 : ℝ) *
    ∑ j ∈ range 3, aeval (2 : ℝ) (hermite j) * aeval (4 : ℝ) (hermite j) / j.factorial = -63 := by
  rw [(hermite_kernel_two_degrees 2 4).1 2]
  norm_num [hermite_succ, Nat.factorial]

-- The same fixture on the diagonal: `K₂(2,2) = 19/2`.
example : ∑ j ∈ range 3, aeval (2 : ℝ) (hermite j) * aeval (2 : ℝ) (hermite j) / j.factorial =
    19 / 2 := by
  norm_num [Finset.sum_range_succ, hermite_succ, Nat.factorial]
