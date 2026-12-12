/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.ClaimBudgetAllocation
import Mathlib.Tactic

open MathlibExt.GameTheory.ClaimBudgetAllocation

example : award 1 2 1 + award 1 2 1 > award 1 2 2 + award 1 2 0 := by norm_num [award]
