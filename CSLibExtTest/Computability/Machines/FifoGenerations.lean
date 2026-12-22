/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.FifoGenerations
public meta import CSLibExt.Computability.Machines.FifoGenerations

open FifoGenerations
private def c : Nat → List Nat | 0 => [1,1,2] | 1 => [3] | _ => []
#guard pop c [0,9] == [9,1,1,2]
#guard level c 1 [0] == [1,1,2]
#guard level c 2 [0] == [3,3]
#guard level c 3 [0] == []
#guard level c 0 [0] == [0]
