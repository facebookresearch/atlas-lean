/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JointRefundPriceLock
import Mathlib.Tactic

open MathlibExt.GameTheory.JointRefundPriceLock

example : receipts 1 (5 / 4) (5 / 4)=25 / 8 := by norm_num [receipts]
