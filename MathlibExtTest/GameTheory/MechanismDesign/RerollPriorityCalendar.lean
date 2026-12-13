/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RerollPriorityCalendar
import Mathlib.Tactic

open MathlibExt.GameTheory.RerollPriorityCalendar

example : extra false [(1 / 2, 4), (1 / 2, 1)] 0=9 / 4 := by norm_num [extra]
