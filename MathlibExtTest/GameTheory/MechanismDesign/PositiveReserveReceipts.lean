/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PositiveReserveReceipts
import Mathlib.Tactic

open MathlibExt.GameTheory.PositiveReserveReceipts

example : receipts (1 / 4) (1 / 2)=1 / 4 := by norm_num [receipts]
