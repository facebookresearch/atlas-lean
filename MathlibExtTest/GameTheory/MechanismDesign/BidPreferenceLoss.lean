/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.BidPreferenceLoss
import Mathlib.Tactic

open MathlibExt.GameTheory.BidPreferenceLoss

example : (readings true (1 / 2)).1=(readings false (3 / 4)).1 := by
  exact ((matched (1 / 2) (3 / 4) (by constructor <;> norm_num)).1).2 (by norm_num)
