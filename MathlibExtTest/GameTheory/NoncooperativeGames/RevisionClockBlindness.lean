/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.RevisionClockBlindness
import Mathlib.Tactic

open MathlibExt.GameTheory.RevisionClockBlindness

example : step (3 / 4) (1 / 10) ![1, 0, 0, 0] 0=7 / 10 := by norm_num [step]
