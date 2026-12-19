/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MatchingMarkets.PrioritySwapDisplacement
import Mathlib.Tactic

open MathlibExt.GameTheory.PrioritySwapDisplacement

example : rank 4 true 0 1=0 ∧ rank 4 true 3 0=1 ∧ rank 4 false 3 0=1 := by decide
