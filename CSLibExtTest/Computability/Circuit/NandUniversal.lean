/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.NandUniversal

open Cslib.Circuits

-- The conjunction is both an output and the input of the negation gate.
private def andAndItsNegation : Circuit Boolean.constantFreeSignature 2 2 :=
  let p : Program Boolean.constantFreeSignature 2 1 :=
    .gate .empty ⟨⟨.and, by decide⟩, .input⟩
  ⟨p.gate ⟨⟨.not, by decide⟩, fun _ => .gate 0⟩, .gate⟩

example : ∃ d : Circuit nandSignature 2 2, d.size ≤ 6 ∧ ∀ x,
    d.eval nandInterpretation x 0 = (x 0 && x 1) ∧
    d.eval nandInterpretation x 1 = !(x 0 && x 1) := by
  obtain ⟨d, hd, hs⟩ := nand_universality.2.1 andAndItsNegation
  refine ⟨d, hs, fun x => ?_⟩
  rw [hd]
  exact ⟨rfl, rfl⟩

-- Repeating an input wire as an output still costs zero gates.
example : ∃ d : Circuit nandSignature 1 3,
    d.size = 0 ∧ d.Computes nandInterpretation (fun x _ => x 0) := by
  let c : Circuit Boolean.constantFreeSignature 1 3 := .wiring _ (fun _ => 0)
  obtain ⟨d, hd, hs⟩ := nand_universality.2.1 c
  exact ⟨d, Nat.eq_zero_of_le_zero hs, fun x => congrFun hd x⟩

-- Constant output bits need no primitive constants when there is at least one input wire.
example : ∃ c : Circuit nandSignature 1 2,
    c.Computes nandInterpretation (fun _ j => decide (j = 0)) :=
  nand_universality.2.2 (by decide) _

-- With no inputs, the first NAND would have no wire to read, nor could an output be selected.
private theorem noWire {g : ℕ} (p : Program nandSignature 0 g) : Wire 0 g → False := by
  induction p with
  | empty => rintro (i | i) <;> exact i.elim0
  | gate p line ih => exact fun _ => ih (line.wires 0)

example : ¬ Nonempty (Circuit nandSignature 0 1) :=
  fun ⟨c⟩ => noWire c.program (c.outputs 0)
