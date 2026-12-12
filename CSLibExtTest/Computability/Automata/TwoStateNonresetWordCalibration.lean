/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.TwoStateNonresetWordCalibration
public meta import CSLibExt.Computability.Automata.TwoStateNonresetWordCalibration

open ResetCensus
#guard run (fun a b => if a then !b else false) [true,true] true == true
#guard run (fun a b => if a then !b else false) [true,false] true == false
