/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.FixedVectorMoments
import Mathlib.Algebra.Field.ZMod

namespace Matrix.FixedVectorMomentTests

private abbrev K := ZMod 2
private abbrev G (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) K
private noncomputable abbrev total (n j : ℕ) :=
  ∑ A : G n, Nat.card {v : Fin n → K // A.val *ᵥ v = v} ^ j

-- Before stabilization the third moment omits all the subspaces of dimension above n.
example : total 2 3 = Nat.card (G 2) * 15 := by
  rw [total, GeneralLinearGroup.sum_pow_natCard_fixedVectors, Nat.card_eq_fintype_card (α := K),
    ZMod.card, show (∑ k ∈ Finset.range (min 2 3 + 1), MathlibExt.gaussBinom 2 3 k) = 15 by decide]

-- In the stable range all sixteen subspaces of the binary three-dimensional space contribute.
example : total 4 3 = Nat.card (G 4) * 16 := by
  rw [total, GeneralLinearGroup.sum_pow_natCard_fixedVectors, Nat.card_eq_fintype_card (α := K),
    ZMod.card, show (∑ k ∈ Finset.range (min 4 3 + 1), MathlibExt.gaussBinom 2 3 k) = 16 by decide]

-- The empty tuple is always fixed. In dimension zero the zero vector is the only vector.
example (n j : ℕ) : total n 0 = Nat.card (G n) ∧ total 0 j = Nat.card (G 0) := by
  constructor <;> simp [total]

end Matrix.FixedVectorMomentTests
