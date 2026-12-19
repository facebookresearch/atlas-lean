/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.GridDisplacementLog
public meta import CSLibExt.Computability.Machines.GridDisplacementLog

open GridLog
private def h : List (Nat × Dir) := [(8,.south),(7,.north),(6,.east)]
#guard scan (fun _ => 0) h 0 == (7,2)
#guard scan (fun _ => 0) h (-1,0) == (6,3)
#guard scan (fun _ => 5) h (9,9) == (5,3)
