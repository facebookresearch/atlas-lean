/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.PeriodicHeadFootprint
public meta import CSLibExt.Computability.Machines.PeriodicHeadFootprint

open HeadFootprint
#guard hull [false,true,true] == (1,-1,1)
#guard hull (List.replicate 4 [false,true,true]).flatten == (4,-1,4)
#guard visits 0 [true,false] == [0,1,0]
