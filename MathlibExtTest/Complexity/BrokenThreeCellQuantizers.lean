/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BrokenThreeCellQuantizers
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Even the best symmetric choice of reconstruction magnitudes cannot attain
-- the asymmetric error on this equal-mass five-site sample. The minimum at
-- each positive point allows the symmetric encoder to choose its best cell.
example (m : ℝ) :
    (13/8:ℝ)<2*min 1 ((1-m)^2)+2*min ((5/2)^2) ((5/2-m)^2) ∧
      ((-5/2-(-5/2))^2+(-1-(-1/2))^2+(0-(-1/2))^2+(1-7/4)^2+(5/2-7/4)^2:ℝ)=13/8 := by
  constructor
  · rw [min_def,min_def]; split_ifs <;>
      nlinarith only [sq_nonneg (m-7/4),sq_nonneg (5/2-m),sq_nonneg (1-m)]
  · norm_num
