/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.PensionTimingLottery
import Mathlib.Tactic

open MathlibExt.GameTheory.PensionTimingLottery

example : receipts 4 2=1 ∧ receipts 1 2=0 := by norm_num [receipts]
