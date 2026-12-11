/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.HeadLocalExitReassembly
public meta import CSLibExt.Computability.Machines.HeadLocalExitReassembly

open HeadQueues
#guard (readMoves 4 0 (record 0 [true,false,false,true] (fun _ => []))).map Prod.fst ==
  some [true,false,false,true]
#guard (readMoves 5 0 (record 0 [true,false,false,true] (fun _ => []))).isNone
