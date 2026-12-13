/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.CrowdedLaunchPrize
import Mathlib.Tactic

open MathlibExt.GameTheory.CrowdedLaunchPrize

example : gain 1 2 1 (2 / 3)=0 := by norm_num [gain]
