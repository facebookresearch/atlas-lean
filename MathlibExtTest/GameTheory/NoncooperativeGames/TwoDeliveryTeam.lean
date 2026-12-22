/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.TwoDeliveryTeam
import Mathlib.Tactic

open MathlibExt.GameTheory.TwoDeliveryTeam

example : net 2 (3 / 4) (3 / 4) (3 / 4)=45 / 32 := by norm_num [net]
