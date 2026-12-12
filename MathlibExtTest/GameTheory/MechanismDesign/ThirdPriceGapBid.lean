/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ThirdPriceGapBid
import Mathlib.Tactic

open MathlibExt.GameTheory.ThirdPriceGapBid

example : risk 5 6 2 = 1 ∧ risk 5 5 2 = 2 := by norm_num [risk]
example : risk 1 0 4 = risk 1 2 4 := by norm_num [risk]
