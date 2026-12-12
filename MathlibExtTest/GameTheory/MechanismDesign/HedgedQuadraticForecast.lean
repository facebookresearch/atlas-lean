/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.HedgedQuadraticForecast
import Mathlib.Tactic

open MathlibExt.GameTheory.HedgedQuadraticForecast

example : wealth 1 (1 / 2) (1 / 2) 0 = -(1 / 4) := by norm_num [wealth]
