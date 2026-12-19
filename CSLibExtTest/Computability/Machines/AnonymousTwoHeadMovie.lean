/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.AnonymousTwoHeadMovie
public meta import CSLibExt.Computability.Machines.AnonymousTwoHeadMovie

open HeadMovie
#guard (lifts (0,0) [(1,-1),(0,0),(-1,1)]).card == 4
#guard (lifts (0,1) [(0,1)]).card == 1
#guard (lifts (0,0) [(2,0)]).card == 0
