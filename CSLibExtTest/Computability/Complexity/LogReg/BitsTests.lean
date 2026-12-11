/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.LogReg.Bits

/-! Checks for the binary incrementer and decrementer machines. -/

namespace Cslib.Complexity.LogReg.TM

open Turing

/-- Incrementing `3 = 0b11` carries through both digits: `bits 4 = [false, false, true]`. -/
example : (3 + 1 : ℕ).bits = [false, false, true] := by
  rw [show (3 + 1 : ℕ) = 2 * (2 * 1) from rfl, bits_two_mul (2 * 1) (by decide),
    bits_two_mul 1 (by decide), Nat.one_bits]

/-- Decrementing `4` borrows through two digits: `bits 3 = [true, true]`. -/
example : (4 - 1 : ℕ).bits = [true, true] := by
  rw [show (4 - 1 : ℕ) = 2 * 1 + 1 from rfl, bits_two_mul_add_one, Nat.one_bits]

/-- The incrementer started on `bits 3` halts on `bits 4`, within the window of radius `4`. -/
example : ∃ p : incTM.RunPath ([] : List Bool),
    p.head = ⟨some incTM.q₀, 0, fun _ => tapeOfList (3 : ℕ).bits, fun _ => 0, []⟩ ∧
    p.last = ⟨none, 0, fun _ => tapeOfList (3 + 1 : ℕ).bits, fun _ => 0, []⟩ ∧
    ∀ c ∈ p, c.workTapePos 0 ∈ window ((3 + 1 : ℕ).size + 1) :=
  exists_runPath_incTM 0 [] 3

#print axioms exists_runPath_incTM
#print axioms exists_runPath_decTM

end Cslib.Complexity.LogReg.TM
