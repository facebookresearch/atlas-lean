/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TapeRangingMidpointProbeBudget
public meta import CSLibExt.Computability.Machines.TapeRangingMidpointProbeBudget

open RangeProbe
private def middle (_ : Fin 2) : Fin 3 := 1
#guard report middle (1 : Fin 5) 0 == report middle (3 : Fin 5) 0
#guard report middle (0 : Fin 5) 1 == 2
