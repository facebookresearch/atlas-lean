/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ScheduledCoinRoster
import Mathlib.Tactic

open MathlibExt.GameTheory.ScheduledCoinRoster

example (p u : ℕ → ℝ) : value 0 p u = 0 := rfl
