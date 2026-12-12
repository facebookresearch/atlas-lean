/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LowDegreeHalfDeviation
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (lin : MultilinearDegreeLE n f 1) (nc : ∃ x y, f x ≠ f y) :
    1/16 ≤ 𝔼 x, if Real.sqrt (𝔼 z, (f z-(𝔼 y, f y))^2)/2 < |f x-(𝔼 y, f y)| then (1:ℝ) else 0 := by
  have H := low_degree_half_deviation f lin nc
  norm_num at H ⊢; exact H
