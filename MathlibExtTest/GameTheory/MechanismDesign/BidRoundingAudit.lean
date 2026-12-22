/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.BidRoundingAudit
import Mathlib.Tactic

open MathlibExt.GameTheory.BidRoundingAudit

example : utilitySum 3 3 - utilitySum 3 1=2 := by norm_num [utilitySum, Finset.sum_range_succ]
