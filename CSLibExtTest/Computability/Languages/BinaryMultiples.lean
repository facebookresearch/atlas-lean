/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.BinaryMultiples

open DFA Language

-- Padding changes neither the represented natural number nor the divisibility test.
example (m : ℕ) (w : List Bool) : false :: w ∈ binaryMultiples m ↔ w ∈ binaryMultiples m := by
  change m ∣ Nat.ofBitsBE (false :: w) ↔ m ∣ Nat.ofBitsBE w
  simp [Nat.ofBitsBE_cons]

example (m : ℕ) : [] ∈ binaryMultiples m := dvd_zero _

-- At modulus one every word is accepted, and a one-state automaton is optimal.
example (w : List Bool) : w ∈ (binaryRemainder 1).accepts := by
  rw [accepts_binaryRemainder]
  exact one_dvd _

example : IsLeast {n : ℕ | ∃ M : DFA Bool (Fin n), M.accepts = binaryMultiples 1} 1 :=
  isLeast_binaryMultiples_stateCount (by decide)

-- The lower bound needs oddness, not primality: eight states cannot handle modulus nine.
example (M : DFA Bool (Fin 8)) : M.accepts ≠ binaryMultiples 9 := by
  intro h
  have hbound := M.le_card_of_accepts_binaryMultiples (by decide : Odd 9) h
  simp at hbound

-- Oddness matters for the separating continuation: at modulus four, different odd
-- states reject the empty word and already coincide after reading any first digit.
example : (1 : ZMod 4) ≠ 3 ∧
    (binaryRemainder 4).acceptsFrom 1 = (binaryRemainder 4).acceptsFrom 3 := by
  refine ⟨by decide, ?_⟩
  ext w
  cases w with
  | nil =>
    change ((1 : ZMod 4) = 0 ↔ (3 : ZMod 4) = 0)
    decide
  | cons b w =>
    simp only [mem_acceptsFrom, evalFrom_cons]
    have heq : (binaryRemainder 4).step 1 b = (binaryRemainder 4).step 3 b := by
      cases b <;> decide
    rw [heq]
