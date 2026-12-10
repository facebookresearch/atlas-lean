/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.IfCirc
meta import CSLibExt.Computability.Circuit.IfCirc

/-! Tests of whole-program substitution, output selection and the empty-input boundary. -/

namespace Cslib.Circuits.IfCirc

local notation "Nand" => (Signature.mk Unit (fun _ => 2))
local notation "evalNand" => ((fun _ x => !(x 0 && x 1)) : Interpretation Nand Bool)

-- Return the last gate, an earlier gate, the last gate again, and a bare input.
private def shared : Circuit signature 2 4 :=
  let lo : Program signature 2 1 := .gate .empty ⟨.literal false, Fin.elim0⟩
  let hi := lo.gate ⟨.literal true, Fin.elim0⟩
  let disj := hi.gate ⟨.select, fun i => if i = 0 then .input 0 else
    if i = 1 then .gate 1 else .input 1⟩
  let neg := disj.gate ⟨.select, fun i => if i = 0 then .gate 2 else
    if i = 1 then .gate 0 else .gate 1⟩
  ⟨neg, fun j => if j = 1 then .gate 2 else if j = 3 then .input 1 else .gate 3⟩

-- A false literal, a true literal and two conditionals cost 3 + 2 + 4 + 4 NAND gates.
#guard (toNand (by decide) shared).size == 13

-- Execute the forward compiler on all four input tuples, checking the actual output order.
#guard [false, true].all fun a => [false, true].all fun b => Id.run do
  let x : Fin 2 → Bool := fun i => if i = 0 then a else b
  let expected := [!(a || b), a || b, !(a || b), b]
  return List.ofFn ((toNand (by decide) shared).eval evalNand x) == expected

-- In the reverse direction, negation uses the same NAND input twice; keep a bare output too.
private def negateAndCopy : Circuit Nand 1 2 :=
  ⟨.gate .empty ⟨(), fun _ => .input 0⟩, fun i => if i = 0 then .gate 0 else .input 0⟩

#guard (ofNand negateAndCopy).size == 4
#guard [false, true].all fun b =>
  List.ofFn ((ofNand negateAndCopy).eval interpretation fun _ => b) == [!b, b]

-- At zero inputs IF-CIRC can still output either literal, whereas NAND cannot output any bit.
example (b : Bool) : ∃ c : Circuit signature 0 1, c.Computes interpretation (fun _ _ => b) :=
  ⟨⟨.gate .empty ⟨.literal b, Fin.elim0⟩, fun _ => .gate 0⟩, fun _ => rfl⟩

example : ¬ Nonempty (Circuit Nand 0 1) := fun ⟨c⟩ => (isEmpty_nand_zero_input (by decide)).false c

-- The obstruction is to a positive number of outputs, not to the empty program itself.
example : Nonempty (Circuit Nand 0 0) := ⟨Circuit.id Nand 0⟩

end Cslib.Circuits.IfCirc
