/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.EqualIncomeChoreWages
import Mathlib.Tactic

open MathlibExt.GameTheory.EqualIncomeChoreWages

example : clears 1 3 (1 / 2) (3 / 2) 1 (1 / 3) := by norm_num [clears, Set.mem_Icc]
