/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FictitiousPlay.LeaderSwitchCharges
import Mathlib.Tactic

open MathlibExt.GameTheory.FictitiousPlay.LeaderSwitchCharges

-- Payoff span across [-2,3] times four switching rounds, not eight separate player changes.
example : (4 : ℝ) * (3 - (-2))=20 := by norm_num
