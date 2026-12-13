/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.OrderedParseRegisterCapacityClock
public meta import CSLibExt.Computability.Languages.OrderedParseRegisterCapacityClock

import Mathlib.Tactic
open RegisterClock
example : capacity [0,2,0] 0=5 ∧ capacity [2,0,0] 0=6 := by decide
example : ¬∃ t : Parse, leaves t=[0,1,0] ∧ 2≤order t := by
  rw [threshold]; decide
example : ∃ t : Parse, leaves t=[1,0,0] ∧ 2≤order t := by
  rw [threshold]; decide
