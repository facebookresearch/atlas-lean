/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.SuccessPrizeSpecialization
import Mathlib.Tactic

open MathlibExt.GameTheory.SuccessPrizeSpecialization

example : net 2 1 (1 / 2)=17 / 8 := by norm_num [net]
