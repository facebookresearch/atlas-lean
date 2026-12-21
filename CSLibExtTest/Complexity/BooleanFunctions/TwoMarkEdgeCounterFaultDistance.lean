/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.TwoMarkEdgeCounterFaultDistance
public meta import CSLibExt.Complexity.BooleanFunctions.TwoMarkEdgeCounterFaultDistance

import Mathlib.Tactic
open EdgeCounter
private def l : Fin 4 → Fin 4 := ![0,1,2,3]
private def r : Fin 4 → Fin 4 := ![1,2,3,0]
example : dist l r 0 2 1 3=0 ∧ dist l r 0 2 0 3=2 := by decide
example : deg l r 0 = 2 ∧ bond l r 0 1 = 1 ∧ bond l r 0 2 = 0 := by decide
