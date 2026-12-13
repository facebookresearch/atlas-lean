/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.OverlappingFreePeakSeekTariffs
public meta import CSLibExt.Computability.Machines.OverlappingFreePeakSeekTariffs

import Mathlib.Tactic
open FreePeak Finset
private def ref (_ : Fin 3) := 2
private def one (i : Fin 3) := if i=1 then 9 else 2
private def two (i : Fin 3) := if i=2 then 2 else 9
private def panel (b : Bool) : Finset (Fin 3) := if b then {0,1} else {1,2}
-- Raising the shared site alone is invisible in both panels, but raising its neighbor too is not.
example : (∀ j,∀ S⊆panel j,bill one S=bill ref S) ∧
    bill two (panel true)≠bill ref (panel true) := by
  constructor
  · intro j S sub; symm; apply ((panels panel ref one).2.mp (by decide)) j S sub
  · decide
