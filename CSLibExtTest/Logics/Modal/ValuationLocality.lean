/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ValuationLocality

open Cslib.Modal

private def nextOnLine (a b : Fin 3) : Prop := b.val = a.val + 1
private def nowhere : KripkeModel (Fin 3) Unit :=
  ⟨⟨0⟩, nextOnLine, fun _ _ => False⟩
private def atLast : KripkeModel (Fin 3) Unit :=
  ⟨⟨0⟩, nextOnLine, fun w _ => w = 2⟩

-- Changing the valuation two steps away is invisible to a one-box formula at the root.
example : nowhere.Satisfies 0 (.box (.atom ())) ↔ atLast.Satisfies 0 (.box (.atom ())) := by
  apply nowhere.satisfies_iff_of_agree_within_depth atLast rfl
  intro v h _
  change False ↔ v = 2
  constructor
  · exact False.elim
  · rintro rfl
    cases h with
    | step h01 hrest =>
      cases hrest with
      | refl => exact (by decide : (2 : Nat) ≠ 1) h01

-- At depth two the two valuations can be distinguished on this same frame.
example : atLast.Satisfies 0 (.box (.box (.atom ()))) := by
  intro v hv w hw
  apply Fin.ext
  exact hw.trans (congrArg (fun n : Nat => n + 1) hv)

example : ¬ nowhere.Satisfies 0 (.box (.box (.atom ()))) := by
  intro h
  exact h 1 rfl 2 rfl
