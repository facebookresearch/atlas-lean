/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.IntervalWinnerAuditRotationObstructions
public meta import CSLibExt.Complexity.BooleanFunctions.IntervalWinnerAuditRotationObstructions

open RangeAudit Finset
example : kept (fun _ : Unit => ({0,1,2} : Finset Nat)) (fun _ => 0) id () := by
  intro x _ ne; exact Nat.pos_of_ne_zero ne
-- A rival can reverse one parent-child comparison without spoiling the other child's report.
example : kept (fun _ : Unit => ({0,2} : Finset Nat)) (fun _ => 0)
      (fun i => if i=1 then 0 else 2*i+1) () ∧
    ¬kept (fun _ : Unit => ({0,1,2} : Finset Nat)) (fun _ => 0)
      (fun i => if i=1 then 0 else 2*i+1) () := by
  constructor
  · intro x mem ne; simp at mem; rcases mem with h|h <;> subst x <;> simp_all
  · intro h; have k := h 1 (by simp) (by decide); contradiction
