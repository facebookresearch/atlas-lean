/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.ClaimFilingClusters
import Mathlib.Tactic

open MathlibExt.GameTheory.ClaimFilingClusters

example : net 5 3 {0, 2}= -2 := by decide
