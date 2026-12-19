/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.DistanceTwoCoalition
import Mathlib.Tactic

open MathlibExt.GameTheory.DistanceTwoCoalition

example : contacts 45 (0 : Fin 4)=(2, 1) := by decide
