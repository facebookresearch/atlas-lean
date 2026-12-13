/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.QuoteLockTwoCharges
import Mathlib.Tactic

open MathlibExt.GameTheory.QuoteLockTwoCharges

example : receipts (2 / 5) (1 / 5)=2 / 25 := by norm_num [receipts]
