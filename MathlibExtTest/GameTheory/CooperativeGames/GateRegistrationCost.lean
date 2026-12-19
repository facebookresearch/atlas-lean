/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.GateRegistrationCost
import Mathlib.Tactic

open MathlibExt.GameTheory.GateRegistrationCost

example : proceeds 2 1 (1 / 3)=1 / 3 := by norm_num [proceeds, Nat.choose]
