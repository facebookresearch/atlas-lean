/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.PriorityTransfer
import Mathlib.Tactic

open MathlibExt.GameTheory.PriorityTransfer

example : award 7 2 4 - award 7 (2 + 3) 4 = 2 := by norm_num [award]
example : award 7 2 4 + award (10 - 7) 4 4 = 4 := by norm_num [award]
