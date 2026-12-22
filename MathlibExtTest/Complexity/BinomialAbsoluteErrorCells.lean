/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinomialAbsoluteErrorCells
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example : (∑ j ∈ range 3, (Nat.choose 2 j : ℝ)*(1/3)^j*(1-1/3)^(2-j)*|(j:ℝ)-2*(1/3)|)
    = 16 / 27 := by
  have h := (binomial_absolute_error_cells 0 1).2 (1/3) (by constructor <;> constructor <;> norm_num)
  convert h.1 using 1; norm_num
