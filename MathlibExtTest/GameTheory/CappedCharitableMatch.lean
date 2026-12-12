/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CappedCharitableMatch
import Mathlib.Tactic

open MathlibExt.GameTheory.CappedCharitableMatch

example : payoff 1 2 1 4 0 = 0 := by simp [payoff]
