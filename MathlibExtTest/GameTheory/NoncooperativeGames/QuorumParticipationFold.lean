/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.QuorumParticipationFold
import Mathlib.Tactic

open MathlibExt.GameTheory.QuorumParticipationFold

example : payoff (3 / 8) (1 / 4) 0=payoff (3 / 8) (1 / 4) 1 := by norm_num [payoff]
