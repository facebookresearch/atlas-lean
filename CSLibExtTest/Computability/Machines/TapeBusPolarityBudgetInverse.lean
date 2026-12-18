/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TapeBusPolarityBudgetInverse
public meta import CSLibExt.Computability.Machines.TapeBusPolarityBudgetInverse

open BusBudget
#guard toggles (fun _ : Bool => false) (fun i => i) false == 1
#guard toggles (fun _ : Bool => false) (fun _ => true) true == 0
