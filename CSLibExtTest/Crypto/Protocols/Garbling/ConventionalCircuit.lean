/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.Garbling.ConventionalCircuit

/-! # Tests for `CSLibExt.Crypto.Protocols.Garbling.ConventionalCircuit` -/

namespace CSLibExtTest.Crypto.Protocols.Garbling.ConventionalCircuit

open Cslib.Crypto.Protocols.Garbling Cslib.Crypto.ProjectiveGarbling

/-- A circuit with `n = 2`, `m = 2` and `q = 3`: wire `2` is `x₀ xor x₁`, and the output wires `3`
and `4` are `x₀ ∧ (x₀ xor x₁)` and `x₁ ∧ (x₀ xor x₁)`. -/
def example₁ : ConventionalCircuit where
  n := 2
  m := 2
  q := 3
  two_le_n := le_rfl
  one_le_m := by decide
  one_le_q := by decide
  A := ![0, 0, 1]
  B := ![1, 2, 2]
  A_lt_B := by decide
  B_lt_gate := by decide
  B_lt_output := by decide
  G := ![xor, and, and]

/-- The canonical evaluation of `example₁` on all four inputs, checked by the kernel. -/
example : ∀ a b : Bool, example₁.eval ![a, b] ⟨0, by decide⟩ = (a && (a ^^ b)) ∧
    example₁.eval ![a, b] ⟨1, by decide⟩ = (b && (a ^^ b)) := by
  decide +kernel

/-- The evaluation equations on an input wire and on a gate's outgoing wire. -/
example (x : Fin example₁.n → Bool) :
    example₁.wireValue x (example₁.n + ((⟨0, by decide⟩ : Fin example₁.q) : ℕ)) =
      (x ⟨0, by decide⟩ ^^ x ⟨1, by decide⟩) := by
  rw [ConventionalCircuit.wireValue_gate]
  exact congrArg₂ xor (example₁.wireValue_input x ⟨0, by decide⟩)
    (example₁.wireValue_input x ⟨1, by decide⟩)

/-- The topology of `example₁` forgets only the gate functions. -/
example : example₁.toTopologicalCircuit.B = ![1, 2, 2] := rfl

/-- Selecting from token pairs of equal length is a projective encoding. -/
example (X : Fin 3 → Bool → List Bool) (hX : ∀ i, (X i false).length = (X i true).length) :
    IsProjectiveEncoding List.length (fun (e : Fin 3 → Bool → List Bool) x => select e x) X :=
  (isProjectiveEncoding_iff _ _ _).2 ⟨X, hX, fun _ => rfl⟩

/-- An encoding whose first token reads the second input bit is not projective. -/
example : ¬ IsProjectiveEncoding List.length
    (fun (_ : Unit) (x : Fin 2 → Bool) (_ : Fin 2) => [x 1]) () := by
  intro h
  have := (h ![false, false] ![false, true] 0).2 rfl
  simp at this

end CSLibExtTest.Crypto.Protocols.Garbling.ConventionalCircuit
