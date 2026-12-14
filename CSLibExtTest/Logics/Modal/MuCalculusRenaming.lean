/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.MuCalculusRenaming

open Cslib.Modal Cslib.Modal.MuCalculus

-- Variable 1 refers to the outer binder. Only variable 2 moves.
example : (MuFormula.nu (.mu (.or (.var 1) (.var 2))) : MuFormula Unit).renameVars Nat.succ =
    .nu (.mu (.or (.var 1) (.var 3))) := rfl

-- Merging two free indices does not capture them in the binder.
example : (MuFormula.mu (.and (.var 0) (.or (.var 1) (.var 3))) : MuFormula Unit).renameVars
    (fun _ => 0) = .mu (.and (.var 0) (.or (.var 1) (.var 1))) := rfl

private def oneWorld : KripkeModel Unit Unit where
  nonempty_world := ⟨()⟩
  rel _ _ := False
  valuation _ _ := False

private def indexTwo (n : Nat) (_ : Unit) : Prop := n = 2

-- Renaming the outside index 0 to 2 changes the environment entry read under `mu`.
example : sat oneWorld indexTwo ((MuFormula.mu (.var 1)).renameVars (fun _ => 2)) () ∧
    ¬ sat oneWorld indexTwo (.mu (.var 1)) () := by
  constructor
  · rw [sat_renameVars]
    intro S pre
    exact pre () rfl
  · intro h
    exact h (fun _ => False) (fun _ hzero => (by decide : (0 : Nat) ≠ 2) hzero)
