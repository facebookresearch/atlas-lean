/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.EntrySpeedCollapse
import Mathlib.Tactic

open MathlibExt.GameTheory.EntrySpeedCollapse

example : utility (19 / 10) true false > 2 * utility (21 / 10) true true := by norm_num [utility]
