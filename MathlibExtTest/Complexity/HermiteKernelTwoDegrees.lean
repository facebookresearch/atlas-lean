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
