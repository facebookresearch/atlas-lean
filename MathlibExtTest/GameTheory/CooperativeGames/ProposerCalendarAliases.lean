/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.ProposerCalendarAliases
import Mathlib.Tactic

open MathlibExt.GameTheory.ProposerCalendarAliases

example : credit (1 / 2) [false, true, true]=(3 / 4 : ℝ) := by norm_num [credit]
