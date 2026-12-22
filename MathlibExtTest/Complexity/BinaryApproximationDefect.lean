/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinaryApproximationDefect
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (u v : ℝ) (hu : u∈Set.Icc (0:ℝ) 1) (hv : v∈Set.Icc (0:ℝ) 1) :
    1/4 ≤ max |(1-1/4)*u+(1/4)*v-0| |(1-3/4)*u+(3/4)*v-1| := by
  have r := binary_approximation_defect (1/4) (3/4) 0 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have z := (r.2.2.2.2.2 u hu v hv).1
  norm_num at z ⊢; exact z
