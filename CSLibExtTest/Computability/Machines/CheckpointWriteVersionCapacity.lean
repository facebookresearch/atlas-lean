/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.CheckpointWriteVersionCapacity
public meta import CSLibExt.Computability.Machines.CheckpointWriteVersionCapacity

open CheckpointBits
private def addr (_ : Fin 3) := false
private def req (i : Fin 4) := (min 2 i.val,false)
#guard (hidden addr req).card == 2
#guard (hidden addr (fun _ : Bool => (3,false))).card == 0
example : ¬∃ (f : Fin 3 → Bool) (g : Fin 3 → Bool), f 0≠g 0 ∧
    cell addr (fun _ => false) f 1 false=cell addr (fun _ => false) g 1 false := by
  rintro ⟨f,g,h,e⟩; exact h e
