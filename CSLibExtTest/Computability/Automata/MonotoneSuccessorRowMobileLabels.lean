/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.MonotoneSuccessorRowMobileLabels
public meta import CSLibExt.Computability.Automata.MonotoneSuccessorRowMobileLabels

open MobileRow
example : Fits (fun _ : Bool => 0) (fun b : Bool => b.toNat) (Equiv.swap true false) := by
  intro i; exact Nat.zero_le _
example : ¬Fits Bool.toNat Bool.toNat (Equiv.swap true false) := by
  intro h; have e := h true; simp at e
