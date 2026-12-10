/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Composition

/-!
# Complementing the output of a NAND circuit

The size bound uses binary NAND gates only; inputs, wire fan-out, and designation of the output
wire are free. Connecting both inputs of one final gate to that output negates its value.
-/

@[expose] public section

namespace Cslib.Circuits

local notation "Nand" => (Signature.mk Unit (fun _ => 2))
local notation "evalNand" => (fun (_ : Unit) (v : Fin 2 → Bool) => !(v 0 && v 1))

/-- **Complementation costs at most one NAND gate.** If a one-output circuit of at most $s$
binary NAND gates computes a Boolean function $f$ of $n$ bits, a circuit of at most $s+1$
binary NAND gates computes its pointwise complement on the same inputs.

Source: B. Barak, [*Introduction to Theoretical Computer
Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf), version of 6 December 2023,
Solved Exercise 4.1 and its solution, p. 179, for some additive constant; the constant $1$ is
proved here. -/
theorem exists_nand_circuit_complement {n s : ℕ} {f : (Fin n → Bool) → Bool}
    (h : ∃ c : Circuit Nand n 1, c.Computes evalNand (single f) ∧ c.size ≤ s) :
    ∃ d : Circuit Nand n 1, d.Computes evalNand (single fun x => !f x) ∧ d.size ≤ s + 1 := by
  obtain ⟨c, hc, hs⟩ := h
  let inv : Circuit Nand 1 1 := ⟨.gate .empty ⟨(), fun _ => .input 0⟩, fun _ => .gate 0⟩
  have hi : inv.Computes evalNand (single fun v => !v 0) := by
    intro v
    funext j
    change (!(v 0 && v 0)) = !v 0
    simp
  exact ⟨inv.comp c, hc.comp hi, by simpa [inv, Circuit.size_comp] using Nat.add_le_add_right hs 1⟩

end Cslib.Circuits
