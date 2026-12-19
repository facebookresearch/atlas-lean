/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.RankTournamentRisk
import Mathlib.Tactic

open MathlibExt.GameTheory.RankTournamentRisk

example : net (9 / 20) (1 / 100) false true true < net (9 / 20) (1 / 100) true true true := by
  norm_num [net]
