/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DeterminantFibersByEntryContentAtPrimePowers

import Mathlib

open Matrix

example (r : Fin 4) :
    let R := ZMod 27
    let D (k : ℕ) (M : Matrix (Fin 2) (Fin 2) R) := ∀ i j, (3 : R) ^ k ∣ M i j
    Nat.card {M : Matrix (Fin 2) (Fin 2) R // M.det = 0 ∧ D r M ∧
      (r.val = 3 ∨ ¬D (r.val + 1) M)} = ![23328, 2592, 80, 1] r := by
  intro R D
  have e := MetaMathlibExt.determinant_fibers_by_entry_content_at_prime_powers
    3 3 r.val (by decide) (by omega) 0
  change Nat.card {M : Matrix (Fin 2) (Fin 2) R // M.det = 0 ∧ D r M ∧
    (r.val = 3 ∨ ¬D (r.val + 1) M)} = _ at e
  rw [e]
  fin_cases r <;> norm_num [dvd_zero]

example :
    let R := ZMod 27
    let D (k : ℕ) (M : Matrix (Fin 2) (Fin 2) R) := ∀ i j, (3 : R) ^ k ∣ M i j
    Nat.card {M : Matrix (Fin 2) (Fin 2) R // M.det = 9 ∧ D 1 M ∧ ¬D 2 M} = 1944 := by
  intro R D
  have e := MetaMathlibExt.determinant_fibers_by_entry_content_at_prime_powers
    3 3 1 (by decide) (by decide) 9
  have h : (3 : ZMod 27) ^ 2 ∣ 9 := ⟨1, by decide⟩
  have k : ¬(3 : ZMod 27) ^ 3 ∣ 9 := by
    rw [show (3 : ZMod 27) ^ 3 = 0 by decide, zero_dvd_iff]; decide
  simpa [h, k, D, R] using e
