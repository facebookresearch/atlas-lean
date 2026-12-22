/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TwoQueueTapeOptimalWeaves
public meta import CSLibExt.Computability.Machines.TwoQueueTapeOptimalWeaves

open QueueWeave
#guard table 0 [1,3] [2] == (3,1)
#guard table 0 [1,1] [1] == (1,3)
#guard bill 0 [1] [] [true] == none
#guard table 2 [] [] == (0,1)
#guard table 0 [10,0] [4] == (20,2)
#guard bill 0 [10,0] [4] [false,true,false] == some 20
