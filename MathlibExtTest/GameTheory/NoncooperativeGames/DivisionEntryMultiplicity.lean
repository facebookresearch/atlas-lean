/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.DivisionEntryMultiplicity
import Mathlib.Tactic

open MathlibExt.GameTheory.DivisionEntryMultiplicity

example : profit 0 2 2=2 / 25 := by norm_num [profit]
