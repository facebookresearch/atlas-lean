/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.SquareZeroRankCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

namespace Matrix

private noncomputable abbrev count (p n r : ℕ) [Fact p.Prime] :=
  Nat.card {A : Matrix (Fin n) (Fin n) (ZMod p) // A ^ 2 = 0 ∧ A.rank = r}

private theorem small (p n r : ℕ) [Fact p.Prime] :
    count p n r = if 2 * r ≤ n then MathlibExt.gaussBinom p n r *
      MathlibExt.gaussBinom p (n - r) r * ∏ j ∈ Finset.range r, (p ^ r - p ^ j) else 0 := by
  have h := natCard_square_zero_rank (ZMod p) n r
  rw [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card, Matrix.card_GL_field (𝔽 := ZMod p) r,
    ZMod.card, ← Finset.prod_range (fun j => p ^ r - p ^ j)] at h
  exact h

example : count 2 4 0 = 1 ∧ count 2 4 1 = 105 ∧ count 2 4 2 = 210 ∧ count 2 4 3 = 0 := by
  simp only [small]; decide
example : count 3 3 1 = 104 ∧ count 3 3 2 = 0 := by simp only [small]; decide
example : count 2 0 0 = 1 ∧ count 2 0 1 = 0 := by simp only [small]; decide

-- A nonzero square-zero 2-by-2 matrix necessarily has rank one. Enumerate its four entries.
private abbrev nonzeroSquareZero (a : Fin 4 → ZMod 2) : Prop :=
  a ≠ 0 ∧ a 0 * a 0 + a 1 * a 2 = 0 ∧ a 0 * a 1 + a 1 * a 3 = 0 ∧
    a 2 * a 0 + a 3 * a 2 = 0 ∧ a 2 * a 1 + a 3 * a 3 = 0

example : (Finset.univ.filter nonzeroSquareZero).card = 3 := by decide
example : count 2 2 1 = 3 := by rw [small]; decide

end Matrix
