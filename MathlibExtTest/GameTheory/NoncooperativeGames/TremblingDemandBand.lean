/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.TremblingDemandBand
import Mathlib.Tactic

open MathlibExt.GameTheory.TremblingDemandBand

example : net (1 / 2) (3 / 4) (1 / 4)=15 / 32 := by norm_num [net]
