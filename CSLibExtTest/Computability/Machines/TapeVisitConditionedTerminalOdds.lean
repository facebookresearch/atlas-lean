/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TapeVisitConditionedTerminalOdds
public meta import CSLibExt.Computability.Machines.TapeVisitConditionedTerminalOdds

import Mathlib.Tactic
open TerminalOdds
example : queues 0 [1,2,1,0,1] 1 = [2,0] := by decide
example : queues 0 [1,2,1,0,1] 0 = [1,1] := by decide
example : ∃ W : Finset (List ℕ), (W.filter (fun l => l.headD 0=2)).card=3 ∧
    (W.filter (fun l => l.headD 0=0)).card=1 := by
  obtain ⟨W,_,r,l,_⟩:=three 2 0; exact ⟨W,by simpa using r,by simpa using l⟩
