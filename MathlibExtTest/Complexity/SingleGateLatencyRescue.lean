/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.SingleGateLatencyRescue
public meta import MathlibExt.Complexity.SingleGateLatencyRescue

open LatencyRescue Tree
private def t := gate 2 (gate 6 input input) (gate 4 input input)
#guard report t [false] 0 0 == some (6,8,6)
#guard time (fix 3 t [false]) == 6
#guard time (fix 3 t [true,false]) == 8
example : IsLeast {k | time (fix k t [false])≤7} 1 :=
  ((rescue t [false]).2 7).2 (by decide) (by decide)
example : ¬∃ k,time (fix k t [false])≤5 :=
  fun h => (by decide : ¬6≤5) (((rescue t [false]).2 5).1.mp h).1
