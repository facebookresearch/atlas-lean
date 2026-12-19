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
