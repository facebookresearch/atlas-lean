/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.MuCalculusSubstitution

open Cslib.Modal Cslib.Modal.MuCalculus

private def nested : MuFormula Bool := .mu (.nu (.or (.var 0) (.or (.var 1) (.var 2))))
private def replacement (_ : Nat) : MuFormula Bool := .nu (.and (.var 0) (.var 1))

-- The two surrounding binders stay bound. The replacement's own binder also stays bound.
-- Its free reference must move past both surrounding binders, from index 1 to index 3.
example : nested.substituteVars replacement =
    .mu (.nu (.or (.var 0) (.or (.var 1) (.nu (.and (.var 0) (.var 3)))))) := rfl

private def singleton : KripkeModel Unit Bool := ⟨⟨()⟩, fun _ _ => False, fun _ _ => False⟩
private def allTrue (_ : Nat) (_ : Unit) : Prop := True
private def insertFree (_ : Nat) : MuFormula Bool := .or (.var 0) .bot

-- The replacement reads the ambient index zero, not the least fixed point's bound variable.
example : sat singleton allTrue ((MuFormula.mu (.var 1)).substituteVars insertFree) () := by
  rw [sat_substituteVars, sat_mu]
  intro S hS
  apply hS ()
  exact Or.inl trivial

-- Capturing that variable would instead give a least fixed point with no satisfying worlds.
example : ¬ sat singleton allTrue (.mu (.or (.var 0) .bot)) () := by
  rw [sat_mu]
  intro h
  exact h (fun _ => False) (fun _ hOr => hOr.elim id id)
