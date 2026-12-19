/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.MatchedSettlementSingularity
import Mathlib.Tactic

open MathlibExt.GameTheory.MatchedSettlementSingularity

example : utilities 1 2 0 0=(1,-1) := by norm_num [utilities]
