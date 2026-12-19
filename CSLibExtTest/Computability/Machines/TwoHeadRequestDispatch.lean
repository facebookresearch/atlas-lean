/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.TwoHeadRequestDispatch
public meta import CSLibExt.Computability.Machines.TwoHeadRequestDispatch

open HeadDispatch
#guard best 0 10 [2,8,1,9] == 6
#guard best 4 4 [4,4] == 0
#guard motion 0 10 [(2,10),(2,8),(1,8),(1,9)] == 6
