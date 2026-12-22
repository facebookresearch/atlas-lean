/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.RingTapeTransferMedianBill
public meta import CSLibExt.Computability.Machines.RingTapeTransferMedianBill

open RingShift
example : Fits 2 (fun i => if i=0 then 1 else -1) (fun i => if i=1 then 1 else 0) (fun _ => 0) := by
  refine ⟨rfl,?_⟩; intro i h; have e : i=0 ∨ i=1 := by omega
  rcases e with rfl|rfl <;> decide
