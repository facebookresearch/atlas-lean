/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ReserveParityLottery
import Mathlib.Tactic

open MathlibExt.GameTheory.ReserveParityLottery

example : receipts 2 5 1 2 0 4=8 := by norm_num [receipts]
