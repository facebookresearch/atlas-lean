/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Randomized.RestartDeadlineSurvivalProducts
public meta import CSLibExt.Complexity.Randomized.RestartDeadlineSurvivalProducts

open DeadlineRestart
private def f (d : Nat) : Rat := if d=3 then 1/5 else 1/3
#guard best {2,3} f 4 4 == 1/9
#guard best {2,3} f 3 3 == 1/5
#guard best {2,3} f 5 5 == 1/15
#guard best {2,3} f 6 6 == 1/27
#guard best ∅ f 5 5 == 1
