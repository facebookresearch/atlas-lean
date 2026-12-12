/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.UnaryStablePowerPredecessorMenus
public meta import CSLibExt.Computability.Automata.UnaryStablePowerPredecessorMenus

open CoreDepth
private def step (_ : Bool) := false
example : Fits (fun _ : Unit => false) (fun _ => ()) (Equiv.refl Unit)
    (fun b => if b then 1 else 0) 1 step := by
  constructor
  · intro x; exact ⟨rfl,rfl⟩
  · intro x t; cases t with
    | zero => cases x <;> decide
    | succ t => rw [Function.iterate_succ_apply']; cases x <;> simp [step]
