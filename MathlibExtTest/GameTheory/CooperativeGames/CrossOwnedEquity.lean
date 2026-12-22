/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.CrossOwnedEquity
import Mathlib.Tactic

open MathlibExt.GameTheory.CrossOwnedEquity

example : accounts 3 (1 / 2) (1 / 2) 2 (10 / 3) (8 / 3) := by norm_num [accounts]
