/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NineteenInPureCubicBaseChanges

import Mathlib

open Polynomial

example :
    letI cubicTestPrime : Fact (Nat.Prime 19) := ⟨by decide⟩
    let P (m : ℕ) := X ^ 3 - C (m : ℚ_[19])
    Nonempty (AdjoinRoot (P 7) ≃ₐ[ℚ_[19]] (Fin 3 → ℚ_[19])) ∧
      Irreducible (P 2) ∧ Irreducible (P 19) ∧ Irreducible (P 361) := by
  dsimp only
  have free (m : ℕ) (hm : m = 2 ∨ m = 7 ∨ m = 19 ∨ m = 361) (p : ℕ) (hp : p.Prime) :
      ¬p ^ 3 ∣ m := by
    intro h
    have pos : 0 < m := by omega
    have le := Nat.le_of_dvd pos h
    have small : p < 8 := by
      by_contra! hn
      have := Nat.pow_le_pow_left hn 3
      omega
    interval_cases p <;> rcases hm with rfl | rfl | rfl | rfl <;> norm_num at *
  have split := (MetaMathlibExt.nineteen_in_pure_cubic_base_changes.{0} 7 (by decide)
    (free 7 (by decide))).2.2.2.2.1
  have irr (m : ℕ) (hm : m = 2 ∨ m = 7 ∨ m = 19 ∨ m = 361) (le : 1 < m) :=
    (MetaMathlibExt.nineteen_in_pure_cubic_base_changes.{0} m le (free m hm)).2.2.2.2.2.1
  exact ⟨split (by decide), irr 2 (by decide) (by decide) (by decide),
    irr 19 (by decide) (by decide) (by decide), irr 361 (by decide) (by decide) (by decide)⟩
