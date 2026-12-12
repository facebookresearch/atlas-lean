/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.SingerElementCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

namespace Matrix.GeneralLinearGroup

private abbrev Fiber (K : Type*) [Field K] (n m : ℕ) :=
  {A : GeneralLinearGroup (Fin n) K // orderOf A = m}

private theorem field_card (p : ℕ) [NeZero p] : Nat.card (ZMod p) = p := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

private theorem count_prime (p n : ℕ) [Fact p.Prime] (hn : 0 < n) :
    Nat.card (Fiber (ZMod p) n (p ^ n - 1)) =
      (∏ i : Fin n, (p ^ n - p ^ i.val)) * (p ^ n - 1).totient / (n * (p ^ n - 1)) := by
  have h := natCard_orderOf_eq_pow_sub_one (ZMod p) n hn
  rwa [field_card, Matrix.card_GL_field, ZMod.card] at h

-- The degree-one edge case q=2 has order one, not zero Singer elements.
example : Nat.card (Fiber (ZMod 2) 1 1) = 1 := (count_prime 2 1 (by decide)).trans (by decide)

-- GL₃(𝔽₂) has 48 elements of order seven, not just its eight cyclic subgroups of that order.
example : Nat.card (Fiber (ZMod 2) 3 7) = 48 := (count_prime 2 3 (by decide)).trans (by decide)

-- Over an odd field, degree two gives 12 elements of order eight.
example : Nat.card (Fiber (ZMod 3) 2 8) = 12 := (count_prime 3 2 (by decide)).trans (by decide)

-- Enumerate the 16 binary matrices independently: exactly two nonidentity matrices cube to I.
example : (Finset.univ.filter fun A : Matrix (Fin 2) (Fin 2) (ZMod 2) =>
    A ^ 3 = 1 ∧ A ≠ 1).card = 2 := by decide

end Matrix.GeneralLinearGroup
