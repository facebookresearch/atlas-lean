/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.DirectMappedTapeHitConflictGraph
public meta import CSLibExt.Computability.Machines.DirectMappedTapeHitConflictGraph

open BankConflict
#guard (compile [] [(true,true)]).1 == false
#guard (compile [] [(true,false),(false,false),(true,true)]).2 == {(true,false)}
#guard resident id false [true,false] == some false
