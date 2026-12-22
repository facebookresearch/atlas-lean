/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.UncalibratedInteractionReadoutsInReadOnceGates
meta import CSLibExt.Complexity.BooleanFunctions.UncalibratedInteractionReadoutsInReadOnceGates

import Mathlib.Tactic
open GateReadouts GateReadouts.Circuit

example : level (gate (tip (1/3) 4) (tip (1/2) (-2))) = 1/3 := by norm_num [level]

example : data 1 (gate (tip (1/2) 1) (tip (1/2) 1)) =
    data 2 (gate (tip (3/4) (1/2)) (tip (1/2) 1)) := by norm_num [data,level]
