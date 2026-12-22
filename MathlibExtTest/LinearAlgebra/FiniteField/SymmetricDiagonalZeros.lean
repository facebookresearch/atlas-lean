/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.SymmetricDiagonalZeros
import Mathlib.Algebra.Field.ZMod

namespace Matrix.SymDiagonalTests

private abbrev K := ZMod 3
private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) K

-- A noninitial set: the two middle coordinates are not both prescribed.
example : 9 * Nat.card {A : M 4 // A.IsSymm ∧ IsUnit A ∧ ∀ i ∈ ({0, 2} : Finset (Fin 4)),
    A i i = 0} = Nat.card {A : M 4 // A.IsSymm ∧ IsUnit A} := by
  have h := Matrix.natCard_isSymm_isUnit_diagonal_zeros K (by decide) 4 (by decide)
    ({0, 2} : Finset (Fin 4))
  rw [Nat.card_eq_fintype_card (α := K), ZMod.card, show ({0, 2} : Finset (Fin 4)).card = 2 by
    decide] at h
  exact h

-- In dimension two, a symmetric matrix [[a,b],[b,c]] has determinant ac−b².
-- Check all ternary triples rather than using the theorem to obtain the counts.
example : (Finset.univ.filter fun v : Fin 3 → K => v 0 * v 2 - v 1 ^ 2 ≠ 0).card = 18 ∧
    (Finset.univ.filter fun v : Fin 3 → K => v 2 = 0 ∧ v 0 * v 2 - v 1 ^ 2 ≠ 0).card = 6 ∧
    (Finset.univ.filter fun v : Fin 3 → K => v 0 = 0 ∧ v 2 = 0 ∧ v 0 * v 2 - v 1 ^ 2 ≠ 0).card
      = 2 := by decide

-- Even dimension is necessary: in dimension one there are invertible symmetric matrices,
-- but none with the sole diagonal entry zero.
example : Nat.card {A : M 1 // A.IsSymm ∧ IsUnit A ∧ A 0 0 = 0} = 0 ∧
    0 < Nat.card {A : M 1 // A.IsSymm ∧ IsUnit A} := by
  have : IsEmpty {A : M 1 // A.IsSymm ∧ IsUnit A ∧ A 0 0 = 0} := ⟨fun A => by
    have hd := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det A.val).mp A.prop.2.1)
    exact hd (A.val.det_fin_one.trans A.prop.2.2)⟩
  have : Nonempty {A : M 1 // A.IsSymm ∧ IsUnit A} := ⟨⟨1, isSymm_one, isUnit_one⟩⟩
  exact ⟨Nat.card_of_isEmpty, Nat.card_pos⟩

end Matrix.SymDiagonalTests
