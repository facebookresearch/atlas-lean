/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.GateIncidence

/-! Tests separating input use, gate-backed outputs and distinct output selections. -/

namespace Cslib.Circuits

local notation "Nand" => (Signature.mk Unit (fun _ => 2))
local notation "evalNand" => ((fun _ x => !(x 0 && x 1)) : Interpretation Nand Bool)

private def both : Program Nand 2 1 := .gate .empty ⟨(), Wire.input⟩

private theorem reads_both (i : Fin 2) : i ∈ both.gateReadInputs := ⟨0, i, rfl⟩

-- One gate with two different input wires attains both component bounds.
private def tight : Circuit Nand 2 1 := ⟨both, fun _ => .gate 0⟩

example : 2 ≤ 2 * tight.size ∧ 1 ≤ tight.size ∧ min 2 (2 * 1) ≤ 2 * tight.size :=
  tight.nand_input_output_size reads_both (fun _ => ⟨(0 : Fin 1), rfl⟩)
    (fun _ _ _ => Subsingleton.elim _ _)

-- Unused declared inputs can exceed the argument budget even with a single gate output.
private def unused : Circuit Nand 3 1 :=
  ⟨.gate .empty ⟨(), fun _ => .input 0⟩, fun _ => .gate 0⟩

example : (∀ j, ∃ g, unused.outputs j = .gate g) ∧
    Function.Injective unused.outputs ∧ ¬ 3 ≤ 2 * unused.size :=
  ⟨fun _ => ⟨(0 : Fin 1), rfl⟩, fun _ _ _ => Subsingleton.elim _ _, by decide⟩

-- Distinct selections, but not all gate-backed: there are more outputs than gates.
private def direct : Circuit Nand 2 2 :=
  ⟨both, fun j => if j = 0 then .gate 0 else .input 1⟩

example : (∀ i, i ∈ direct.program.gateReadInputs) ∧
    Function.Injective direct.outputs ∧ ¬ 2 ≤ direct.size :=
  ⟨reads_both, by unfold Function.Injective; decide, by decide⟩

-- All inputs are read and every output is gate-backed, but the same gate is named twice.
private def repeated : Circuit Nand 2 2 := ⟨both, fun _ => .gate 0⟩

example : (∀ i, i ∈ repeated.program.gateReadInputs) ∧
    (∀ j, ∃ g, repeated.outputs j = .gate g) ∧ ¬ 2 ≤ repeated.size :=
  ⟨reads_both, fun _ => ⟨(0 : Fin 1), rfl⟩, by decide⟩

-- Dropping directly selected inputs from the dependence statement would lose this projection.
private def bare : Circuit Nand 2 1 := Circuit.wiring Nand (fun _ => 1)

example : ¬ DependsOn (bare.eval evalNand) bare.program.gateReadInputs := by
  intro h
  have e := congrFun (h (x := fun _ => true) (y := fun _ => false)
    (fun _ ⟨j, _⟩ => Fin.elim0 j)) 0
  contradiction

end Cslib.Circuits
