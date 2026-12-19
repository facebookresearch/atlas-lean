/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TernaryBudgetPartition

open InformationTheory Real Finset

-- For four trits the tilt r=1/4 gives base 21/8 for the word-count estimate.
example := by
  have h := (ternary_budget_partition 4).1 (1/4) (by norm_num) (by norm_num)
  norm_num [Real.sqrt_div] at h
  exact h
