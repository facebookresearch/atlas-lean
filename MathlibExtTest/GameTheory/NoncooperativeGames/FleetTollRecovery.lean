/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.FleetTollRecovery
import Mathlib.Tactic

open MathlibExt.GameTheory.FleetTollRecovery

example : cost 4 1 3 3 1 1=10 := by norm_num [cost]
