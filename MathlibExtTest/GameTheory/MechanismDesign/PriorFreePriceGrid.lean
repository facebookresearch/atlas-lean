/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PriorFreePriceGrid
import Mathlib.Tactic

open MathlibExt.GameTheory.PriorFreePriceGrid

-- On levels 1, 2 and 4 the pricing lottery (1/2,1/4,1/4) earns half of each realized value.
example : receipts (fun i => (2 : ℝ) ^ i) (fun i => if i=0 then 1 / 2 else 1 / 4) 2 = 2 := by
  norm_num [receipts, Finset.sum_range_succ]
example : increment (fun i => (2 : ℝ) ^ i) 2 = 1 / 2 := by norm_num [increment]
