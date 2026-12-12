/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.NandConditional

/-! # Tests for conditional composition of NAND circuits -/

open Cslib.Circuits

local notation "Nand" => (Signature.mk Unit (fun _ => 2))
local notation "evalNand" => (fun (_ : Unit) (v : Fin 2 → Bool) => !(v 0 && v 1))

private def negateFirst : Circuit Nand 2 1 :=
  ⟨.gate .empty ⟨(), fun _ => .input 0⟩, fun _ => .gate 0⟩

-- The second gate reads the first gate twice: this is a shared wire, not two subtrees.
private def both : Circuit Nand 2 1 :=
  let p : Program Nand 2 1 := .gate .empty ⟨(), Wire.input⟩
  ⟨p.gate ⟨(), fun _ => .gate 0⟩, fun _ => .gate 1⟩

example : (negateFirst.nandConditional both).size = 7 := rfl

-- Check the actual straight-line program on all data bits and both selector values.
example : ∀ a b sel : Bool,
    (negateFirst.nandConditional both).eval evalNand (Fin.cons a (Fin.cons b fun _ => sel)) 0 =
      (if sel then a && b else !a) := by decide

-- Two zero-gate branches may designate different input wires directly.
private def swappedProjections : Circuit Nand 3 1 :=
  (Circuit.wiring Nand (fun _ : Fin 1 => (1 : Fin 2))).nandConditional
    (Circuit.wiring Nand (fun _ => 0))

example : swappedProjections.size = 4 := rfl

example : ∀ a b sel : Bool,
    swappedProjections.eval evalNand (Fin.cons a (Fin.cons b fun _ => sel)) 0 =
      (if sel then a else b) := by decide
