/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.RecursiveStateGrammar
public meta import CSLibExt.Computability.Languages.ContextFree.RecursiveStateGrammar

open ReturnGrammar
private def net : List (Nat × Edge Bool Nat) :=
  [(0,.call 1 2),(1,.read true 3),(3,.ret),(2,.read false 3)]
example : [true,false] ∈ (grammar net 0).language := by
  apply (correctness _ _ _).2
  apply Runs.call (e := 1) (t := 2) (by decide)
  apply Runs.read (t := 3) (by decide)
  apply Runs.ret (by decide)
  apply Runs.read (t := 3) (by decide)
  exact Runs.ret (by decide) .done
example : ¬Runs ([] : List (Nat × Edge Bool Nat)) [0] [] := by intro h; cases h <;> simp_all
