/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.SingleClientClockRelayDoubleLift
public meta import CSLibExt.Computability.Automata.SingleClientClockRelayDoubleLift

import Mathlib.Tactic
open RelayLift Equiv

example : (∃ f, fits (1 : Perm (Fin 1)) (fun _ => 1) (fun _ => 1) f) :=
  (capacity ..).mpr (fun _ => le_rfl)

-- `observed` on each kind of state: two clock ticks on the core, the type on outer states.
example : observed (d := fun _ => 1) (u := fun _ => 1) (finRotate 3) (.core 0) = 2 := by decide
example : observed (d := fun _ => 1) (u := fun _ => 1) (finRotate 3) (.direct 1 0) = 1 := by
  decide
example : observed (d := fun _ => 1) (u := fun _ => 1) (finRotate 3) (.client 2 0) = 2 := by
  decide
