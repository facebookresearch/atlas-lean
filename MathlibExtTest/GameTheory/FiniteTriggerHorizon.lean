/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FiniteTriggerHorizon
import Mathlib.Tactic

open MathlibExt.GameTheory.FiniteTriggerHorizon

example : value 5 1 (1 / 2) 2 = 2 ∧ plan 5 1 3 0 (1 / 2) 2 [true] 0 = 5 := by norm_num [plan, value]
