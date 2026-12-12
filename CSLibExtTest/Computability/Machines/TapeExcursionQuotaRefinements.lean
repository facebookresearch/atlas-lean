/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TapeExcursionQuotaRefinements
public meta import CSLibExt.Computability.Machines.TapeExcursionQuotaRefinements

open TripQuota
#guard ways [{0,1,2},{0,1,2}] 2 0 == 1
#guard ways [{0,1,2},{0,1,2}] 2 1 == 2
#guard emit [[true,true],[],[false]] == [some true,some true,none,none,some false,none]
#guard ways [{0},{0}] 0 2 == 1
#guard ways [{0,2},{0,2}] 1 1 == 0
#guard walk 0 [true,true,false,false,true,false] == some 0
#guard walk 0 [false,true] == none
