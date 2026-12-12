/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.WeightedAbstractTransitionFit
public meta import CSLibExt.Computability.Automata.WeightedAbstractTransitionFit

open AbstractStep
private def m : DFA Bool Bool := ⟨fun q a => xor q a,false,{false}⟩
#guard cell m id (fun _ _ => 2) false true true == 2
#guard cell m id (fun _ _ => 2) false true false == 0
