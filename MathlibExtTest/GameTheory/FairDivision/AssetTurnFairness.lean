/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.AssetTurnFairness
import Mathlib.Tactic

open MathlibExt.GameTheory.AssetTurnFairness

example : block (1 / 2) true (-(3 / 5)) 2=3 / 5 := by norm_num [block]
