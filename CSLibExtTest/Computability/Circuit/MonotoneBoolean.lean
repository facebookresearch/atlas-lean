/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.MonotoneBoolean
import Cslib.Computability.Circuit.Complexity

/-! Checks for shared gates, empty tuples, and the obstruction to completeness. -/

namespace Cslib.Circuits.MonotoneBoolean

-- Output the disjunction both on its own wire and as an argument of a later conjunction.
private def shared : Circuit signature 3 2 :=
  let p : Program signature 3 1 := .gate .empty
    ⟨⟨.or, by decide⟩, fun a => if a = 0 then .input 0 else .input 1⟩
  let q := p.gate ⟨⟨.and, by decide⟩, fun a => if a = 0 then .gate 0 else .input 2⟩
  ⟨q, fun j => if j = 0 then .gate 0 else .gate 1⟩

example (x : Fin 3 → Bool) : List.ofFn (shared.eval interpretation x) =
    [x 0 || x 1, (x 0 || x 1) && x 2] := rfl

-- All target tuples can be produced when there are no inputs, including unequal constant bits.
example {m : ℕ} (f : (Fin 0 → Bool) → Fin m → Bool) :
    ∃ c : Circuit signature 0 m, c.Computes interpretation f := by
  apply (exists_computes_iff_monotone f).2
  intro x y _
  rw [Subsingleton.elim x y]

-- The empty output tuple is realizable independently of input arity.
example {n : ℕ} (f : (Fin n → Bool) → Fin 0 → Bool) :
    ∃ c : Circuit signature n 0, c.Computes interpretation f :=
  (exists_computes_iff_monotone f).2 (fun _ _ _ j => j.elim0)

-- The concrete forbidden truth table also rules out CSLib's completeness property.
example : ¬ interpretation.IsComplete := fun h =>
  not_computes_not (h.exists_computes_single (fun x : Fin 1 → Bool => !(x 0)))

end Cslib.Circuits.MonotoneBoolean
