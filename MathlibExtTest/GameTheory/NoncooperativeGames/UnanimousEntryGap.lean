/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.UnanimousEntryGap
import Mathlib.Tactic

open MathlibExt.GameTheory.UnanimousEntryGap

example : gains 4 (5 / 9) (1 / 5)=(0, 0) := by norm_num [gains]
