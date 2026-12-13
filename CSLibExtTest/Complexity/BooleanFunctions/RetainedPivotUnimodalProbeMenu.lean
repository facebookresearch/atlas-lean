/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.RetainedPivotUnimodalProbeMenu
public meta import CSLibExt.Complexity.BooleanFunctions.RetainedPivotUnimodalProbeMenu

open PeakProbe
#guard sides 4 == (4,7)
example : ¬right (win 4) 4 12 5 := by
  intro h; have e := (menu 4).2.1 5 |>.1 h; exact (by decide : ¬(5=4 ∨ 5=7)) e
