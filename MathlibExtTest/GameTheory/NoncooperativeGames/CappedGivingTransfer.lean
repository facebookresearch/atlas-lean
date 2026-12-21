/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.CappedGivingTransfer
import Mathlib.Tactic

open MathlibExt.GameTheory.CappedGivingTransfer

example : utility (3 / 4) (1 / 5) (1 / 40)=99 / 800 := by norm_num [utility]
