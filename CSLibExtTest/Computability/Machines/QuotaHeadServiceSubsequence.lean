/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.QuotaHeadServiceSubsequence
public meta import CSLibExt.Computability.Machines.QuotaHeadServiceSubsequence

open QuotaHead
#guard best 0 0 [5,-1,2] 1 == some 2
#guard best 0 0 [5,-1,2] 3 == some 16
#guard best 0 0 [] 1 == none
#guard best (-3) 2 [] 0 == some 5
#guard best 2 2 [2,2] 2 == some 0
example : Feasible 0 0 [5,-1,2] 1 2 := (optimum _ _ _ _).1 2 |>.2 ⟨2,by decide,le_rfl⟩
