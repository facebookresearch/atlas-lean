/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BalancedPrefixDiscount
import Mathlib.Tactic

open MathlibExt.GameTheory.BalancedPrefixDiscount

example : value 2 (fun k => (1 / 2 : ℝ) ^ k) (fun k => if k=1 then 1 else 0) = 1 / 2 := by
  norm_num [value, Finset.sum_range_succ]
