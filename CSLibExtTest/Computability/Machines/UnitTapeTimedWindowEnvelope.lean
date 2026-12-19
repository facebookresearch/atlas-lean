/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.UnitTapeTimedWindowEnvelope
public meta import CSLibExt.Computability.Machines.UnitTapeTimedWindowEnvelope

open HeadWindow
example : Walk (fun i : Fin 3 => if i=1 then (-1 : Int) else 0) := by unfold Walk; decide
example : ¬Walk (fun _ : Fin 2 => (0 : Int)) := by unfold Walk; decide
private def onlyZero (_ : Fin 2) : Int := 0
example : ¬∃ x,Walk x ∧ ∀ t,onlyZero t≤x t ∧ x t≤onlyZero t := by
  rintro ⟨x,walk,ok⟩; have pair := (envelope onlyZero onlyZero rfl rfl).1.1 ⟨x,walk,ok⟩ 1 1
  exact (by decide : ¬((0+(1 : Int)+1)/2≤(0+1)/2+((1-1 : Nat):Int))) pair
