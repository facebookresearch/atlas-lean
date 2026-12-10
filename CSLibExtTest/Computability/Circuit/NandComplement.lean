/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.NandComplement

/-! # The complement of a zero-gate projection -/

open Cslib.Circuits

example : ∃ d : Circuit ⟨Unit, fun _ => 2⟩ 2 1,
    d.Computes (fun _ v => !(v 0 && v 1)) (single fun x => !x 1) ∧ d.size ≤ 1 := by
  apply exists_nand_circuit_complement (s := 0) (f := fun x : Fin 2 → Bool => x 1)
  exact ⟨.wiring _ (fun _ => 1), fun _ => rfl, le_rfl⟩
