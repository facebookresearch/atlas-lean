/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.TwoTierExclusionPricing
import Mathlib.Tactic

open MathlibExt.GameTheory.TwoTierExclusionPricing

example : receipts 9 1000 100 1 = 11 := by norm_num [receipts, price]
example : receipts 0 2 2 1 = 2 := by norm_num [receipts, price]
example : receipts 0 3 2 1 = 6 := by norm_num [receipts, price]
