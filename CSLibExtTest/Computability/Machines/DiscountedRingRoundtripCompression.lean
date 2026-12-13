/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.DiscountedRingRoundtripCompression
public meta import CSLibExt.Computability.Machines.DiscountedRingRoundtripCompression

import Mathlib.Tactic
open RingFare Finset
example : (∀ i : Fin 4, fare (fun _ => 1) (fun _ => 3) {i}=fare (fun _ => 2) (fun _ => 2) {i}) ∧
    fare (fun _ : Fin 4 => 1) (fun _ => 3) {0,1}≠fare (fun _ : Fin 4 => 2) (fun _ => 2) {0,1} := by
  decide
