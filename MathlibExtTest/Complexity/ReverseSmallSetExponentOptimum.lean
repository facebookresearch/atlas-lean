/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ReverseSmallSetExponentOptimum
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example : IsGLB ((fun r : ℝ => 1/(1-r)+1/(1-(1/2)^2/r)) '' Set.Ioo ((1/2:ℝ)^2) 1) 4 := by
  have h := (reverse_small_set_exponent_optimum (1/2) 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1
  norm_num at h ⊢; exact h
