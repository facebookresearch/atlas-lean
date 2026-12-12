/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.HankelCount
import Mathlib.Algebra.Field.ZMod

namespace Matrix

private abbrev HankelFamily (K : Type*) (n : ℕ) :=
  {A : Matrix (Fin n) (Fin n) K // ∃ s : ℕ → K, A = hankelFin n s}

private abbrev NonsingularHankel (K : Type*) [Field K] (n : ℕ) :=
  {A : Matrix (Fin n) (Fin n) K // (∃ s : ℕ → K, A = hankelFin n s) ∧ A.det ≠ 0}

example : Nat.card (HankelFamily (ZMod 2) 1) = 2 ∧
    Nat.card (NonsingularHankel (ZMod 2) 1) = 1 := by
  have h := natCard_nonsingular_hankel (K := ZMod 2) (n := 1) (by decide)
  rw [Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card] at h
  exact h

example : Nat.card (HankelFamily (ZMod 3) 3) = 243 ∧
    Nat.card (NonsingularHankel (ZMod 3) 3) = 162 := by
  have h := natCard_nonsingular_hankel (K := ZMod 3) (n := 3) (by decide)
  rw [Nat.card_eq_fintype_card (α := ZMod 3), ZMod.card] at h
  exact h

-- An independent kernel computation: [[a,b],[b,c]] is invertible iff ac−b² is nonzero.
example : (Finset.univ.filter fun x : Fin 3 → ZMod 2 => x 0 * x 2 - x 1 ^ 2 ≠ 0).card = 4 := by
  decide

-- Check the indexing convention against the three antidiagonals in the preceding computation.
example (s : ℕ → ZMod 2) : (hankelFin 2 s).det = s 0 * s 2 - s 1 ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [hankelFin, pow_two]

end Matrix
