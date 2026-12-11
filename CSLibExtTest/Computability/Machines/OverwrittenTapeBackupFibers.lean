/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.OverwrittenTapeBackupFibers
public meta import CSLibExt.Computability.Machines.OverwrittenTapeBackupFibers

open TapeBackup
#guard (touched [(1,true),(1,false),(2,true)]).card == 2
#guard !(applyWrites [(1,true),(1,false)] (fun _ : Nat => true) 1)
#guard applyWrites ([] : List (Nat × Bool)) (fun i => i==4) 4
