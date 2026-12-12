/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.ClockDisplayResidualPeriod
public meta import CSLibExt.Computability.Automata.ClockDisplayResidualPeriod

open ClockPeriod
private def display (n : Nat) := n%12
example : display (17+720)=display 17 := by decide
example : tick display 11=0 := rfl
example := phases display 720 (by decide) (fun n => by unfold display; omega)
