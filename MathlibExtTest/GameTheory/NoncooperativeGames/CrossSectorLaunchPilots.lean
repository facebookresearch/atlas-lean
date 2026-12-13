/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.CrossSectorLaunchPilots
import Mathlib.Tactic

open MathlibExt.GameTheory.CrossSectorLaunchPilots

example : wave 3 3 id id 1 0 2=2 := by decide
