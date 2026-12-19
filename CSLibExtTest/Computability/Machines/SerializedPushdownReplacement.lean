/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.SerializedPushdownReplacement
public meta import CSLibExt.Computability.Machines.SerializedPushdownReplacement

open StackBurst
#guard macroStep ((3,true),[4,5]) ([3,7],2) == some ([5,4,7],3)
#guard macroStep ((3,false),[]) ([3],2) == some ([],2)
#guard macroStep ((2,true),[0]) ([3],2) == none
