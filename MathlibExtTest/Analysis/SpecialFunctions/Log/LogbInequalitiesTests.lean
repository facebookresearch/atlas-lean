/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Log.LogbInequalities
import Mathlib.Tactic.NormNum

/-!
# Logarithm-inequality tests

Concrete positive instances of each public logarithm inequality.
-/

@[expose] public section

example :
    Real.logb 2 2 + Real.logb 2 4 + 2 ≤ 2 * Real.logb 2 (2 + 4) :=
  Real.ld_sum_inequality (by norm_num) (by norm_num)

example :
    1 + Real.logb 2 2 + Real.logb 2 4 < 2 * Real.logb 2 (2 + 4) :=
  Real.ld_ld_1_less (by norm_num) (by norm_num)

example :
    Real.logb 2 (1 + 2 + 4) ≤
      1 + Real.logb 2 (1 + 2) + Real.logb 2 (1 + 4) :=
  Real.ld_le_2ld (by norm_num) (by norm_num)

example :
    1 + Real.logb 2 2 + Real.logb 2 4 ≤ 2 * Real.logb 2 (2 + 4 - 1) :=
  Real.ld_ld_less2 (by norm_num) (by norm_num)

example :
    Real.logb 3 2 + Real.logb 3 4 ≤ 2 * Real.logb 3 (2 + 4) :=
  Real.plus_log_le_2log_plus (by norm_num) (by norm_num) (by norm_num)
