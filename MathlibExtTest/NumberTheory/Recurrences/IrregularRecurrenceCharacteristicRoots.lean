/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.IrregularRecurrenceCharacteristicRoots
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MetaMathlibExt

-- Different initial parities produce a regular alternating sequence.
example : IsRegularMod (fun n => (n % 2 : ℕ)) 2 := by
  have hw : ∀ n : ℕ, (((n + 2) % 2 : ℕ) : ℤ) = 0 * ((n + 1) % 2 : ℕ) + 1 * (n % 2 : ℕ) := by
    intro n
    omega
  have h := isRegularMod_two_iff_of_two_dvd_discr (a := 0) (b := 1)
    (w := fun n => (n % 2 : ℕ)) hw (by decide) (by decide)
  exact h.2.mpr (by decide)

-- A distinct-root eigenline over ZMod5 is geometric and irregular.
example : ¬ IsRegularMod (fun n => (2 : ℤ) ^ n) 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hw : ∀ n : ℕ, (2 : ℤ) ^ (n + 2) = 3 * 2 ^ (n + 1) + (-2) * 2 ^ n := by
    intro n
    rw [pow_succ, pow_succ]
    ring
  have h := not_isRegularMod_iff_of_legendreSym_eq_one hw (p := 5) (by decide)
    (by decide) (by decide) (by norm_num [legendreSym])
  exact (h.2 (2 : ZMod 5) 1 (by norm_num) (by norm_num)).2.1.mpr (Or.inl (by norm_num))

-- The repeated-root criterion also applies to regular sequences, e.g. w_n=n modulo3.
example : IsRegularMod (fun n : ℕ => (n : ℤ)) 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hw : ∀ n : ℕ, (n + 2 : ℤ) = 2 * (n + 1) + (-1) * n := by
    intro n
    omega
  have h := not_isRegularMod_iff_of_dvd_discr hw (p := 3) (by decide)
    (by decide) (by decide) (by decide)
  by_contra hi
  have hbad := h.2.1.mp hi
  norm_num at hbad

#print axioms isRegularMod_two_iff_of_two_dvd_discr
#print axioms not_isRegularMod_iff_of_legendreSym_eq_one
#print axioms not_isRegularMod_iff_of_dvd_discr
