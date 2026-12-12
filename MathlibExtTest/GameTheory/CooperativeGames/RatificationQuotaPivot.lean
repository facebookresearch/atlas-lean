/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.RatificationQuotaPivot
import Mathlib.Tactic

open MathlibExt.GameTheory.RatificationQuotaPivot

example : passed {0, 2} 2 4 ∧ ¬passed {0, 2} 2 3 := by unfold passed; decide
