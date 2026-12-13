/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.BestSingleBackupList
import Mathlib.Tactic

open MathlibExt.GameTheory.BestSingleBackupList

example : payoff [(1 / 4, 7 / 2), (1 / 2, 2)]=13 / 8 := by norm_num [payoff]
