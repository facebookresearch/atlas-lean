/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TapeServiceReversalFrontiers
public meta import CSLibExt.Computability.Machines.TapeServiceReversalFrontiers

open TurnFront
private def boxes : List (Int × Int) := [(-2,-1),(1,3)]
#guard (frontier 0 true boxes false 0).card == 0
#guard frontier 0 true boxes false 1 == Finset.Icc (-2) (-1)
#guard (frontier 0 true boxes true 1).card == 0
example : Serves 0 true boxes false 1 (-2) := ((endpoint 0 true boxes).1 ..).1 (by decide)
example : ¬Serves 0 true boxes false 0 (-2) := fun h =>
  (by decide : (-2:Int) ∉ frontier 0 true boxes false 0) (((endpoint 0 true boxes).1 ..).2 h)
