/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.SilentSentinelSingletonLieBudget
public meta import CSLibExt.Complexity.BooleanFunctions.SilentSentinelSingletonLieBudget

open SilentSearch
example : win 7 2 (fun _ : Fin 3 => 2) ∧ ¬win 6 2 (fun _ : Fin 3 => 2) := by
  rw [(depth (fun _ : Fin 3 => 1) 1).1 7,(depth (fun _ : Fin 3 => 1) 1).1 6]; decide
-- Three equal ordinary budgets of one and silent budget one require three fixed probes per name.
#guard (3:Nat)*(1+1+1) == 9
