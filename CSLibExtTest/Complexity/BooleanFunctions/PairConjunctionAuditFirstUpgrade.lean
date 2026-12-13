/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.PairConjunctionAuditFirstUpgrade
public meta import CSLibExt.Complexity.BooleanFunctions.PairConjunctionAuditFirstUpgrade

import Mathlib.Tactic
open PairUpgrade Finset
example : distance (fun _ => 1) ({0,1,2} : Finset (Fin 5)) {0,1,3}=4 := by decide
example : distance (fun _ => 1) ({0,1,2} : Finset (Fin 5)) {0,3,4}=6 := by decide

private def absent : Finset (Finset (Fin 5)) := {{0,2},{0,3},{1,2},{1,3}}
private def paid (s : Finset (Fin 5)) := if s ∈ absent then 1 else 2
example : distance paid {0,2,3} {1,2,3}=4 := by decide
example : distance (fun e => paid e+(if e={0,2} then 1 else 0)) {0,2,3} {1,2,3}=5 := by decide
