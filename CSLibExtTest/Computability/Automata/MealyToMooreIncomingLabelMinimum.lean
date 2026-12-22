/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.MealyToMooreIncomingLabelMinimum
public meta import CSLibExt.Computability.Automata.MealyToMooreIncomingLabelMinimum

open EdgeToState
private def lastEdge (_ : Unit) (b : Bool) := ((),b)
#guard arrive lastEdge ((),false) [true] == ((),true)
#guard arrive lastEdge ((),true) [] == ((),true)
example : (signature lastEdge ((),false)).2=(signature lastEdge ((),true)).2 := rfl
