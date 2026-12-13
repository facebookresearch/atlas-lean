/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.CyclicNeighborTicketDistanceFrontier
public meta import CSLibExt.Complexity.BooleanFunctions.CyclicNeighborTicketDistanceFrontier

import Mathlib.Tactic
open RingTickets
private def rotor : Equiv.Perm (Fin 8) := Equiv.addRight 1
private def tickets (i : Fin 8) := if i.val%4<2 then 1 else 0
example : ∀ i, 1 ≤ gap rotor tickets i (rotor i) := by decide
example : gap rotor tickets 3 7=0 := by decide
