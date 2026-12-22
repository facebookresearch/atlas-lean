/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.OutcomeShiftForecast
import Mathlib.Tactic

open MathlibExt.GameTheory.OutcomeShiftForecast

example : payment (1 / 2) (1 / 2) 3 - payment (1 / 2) 0 3=1 / 4 := by norm_num [payment]
