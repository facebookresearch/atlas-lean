/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.SKIContextualCycle
public meta import CSLibExt.Computability.Machines.SKIContextualCycle

open CombinatorTrace CombinatorTrace.Term
#guard stepAt [] (app I K) == some K
#guard stepAt [true] (app S (app I K)) == some (app S K)
#guard stepAt [false,true] (app S K) == none
example := examples I S 7
