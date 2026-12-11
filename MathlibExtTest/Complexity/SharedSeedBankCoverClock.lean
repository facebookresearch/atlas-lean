/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.SharedSeedBankCoverClock
public meta import MathlibExt.Complexity.SharedSeedBankCoverClock

open SeedBank
private def g (b : Bool) : Finset Bool := {b}
#guard covers [false,true] g 2 {true,false} == 2
#guard time g {true,false} [false,false,true] == some 3
#guard time g {true,false} [false,false] == none
