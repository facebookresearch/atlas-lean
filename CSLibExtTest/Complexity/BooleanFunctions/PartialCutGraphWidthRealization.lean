/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.PartialCutGraphWidthRealization
public meta import CSLibExt.Complexity.BooleanFunctions.PartialCutGraphWidthRealization

open CutConflict
example : Fits (fun a b : Bool => a≠b) id (fun x => decide (x.1=x.2.2)) := by
  intro a b h; simp [h]
example (d : Unit × (Bool × Bool) → Bool) : ¬Fits (· ≠ ·) (fun _ => ()) d := by
  intro h; obtain ⟨l,r⟩ := h false true (by decide); rw [l] at r; cases r
