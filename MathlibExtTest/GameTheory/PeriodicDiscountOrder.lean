/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PeriodicDiscountOrder
import Mathlib.Tactic

open MathlibExt.GameTheory.PeriodicDiscountOrder

example : block (1 / 2) [true, false] = 1 ∧ block (1 / 2) [false, true] = 1 / 2 := by
  norm_num [block]
example : block 0 [false, true, true] = 0 := by norm_num [block]
