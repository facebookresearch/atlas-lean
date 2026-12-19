/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.ReinstatedClaimCollection
import Mathlib.Tactic

open MathlibExt.GameTheory.ReinstatedClaimCollection

example : net 10 2 5 (1 / 10) 2=22 / 15 := by norm_num [net]
