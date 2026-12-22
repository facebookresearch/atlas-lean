/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.CyclicStateSensorNecklaceCapacity
public meta import CSLibExt.Computability.Automata.CyclicStateSensorNecklaceCapacity

open CycleSense
#guard (orbit (fun _ : ZMod 3 => false)).card == 1
#guard (orbit (fun i : ZMod 3 => i==0)).card == 3
#guard (orbit (fun i : ZMod 4 => i.val%2==0)).card == 2
