/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanCircuits.RegisteredWireRetimingCap
public meta import CSLibExt.Complexity.BooleanCircuits.RegisteredWireRetimingCap

open WirePhase
example : Legal (fun _ : Unit => false) (fun _ => true) (fun _ => 3) (fun _ => 1)
    (fun q => if q then -2 else 0) := by intro e; cases e; decide
example : ¬Legal (fun _ : Unit => false) (fun _ => false) (fun _ => 3) (fun _ => 1)
    (fun _ => 0) := fun h => (by decide : ¬(3:Int) ≤ 1) (h ()).2

example : ¬∃ r : Bool → Int,Legal (fun _ : Unit => false) (fun _ => false)
    (fun _ => 3) (fun _ => 1) r := by
  rintro ⟨r,h⟩; have bad := (h ()).2
  change (3:Int)+r false-r false ≤ 1 at bad; omega
