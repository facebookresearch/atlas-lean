/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.NilpotentRankCount
import Mathlib.Algebra.Field.ZMod

namespace Matrix

private abbrev NilFiber (p n r : ℕ) [Fact p.Prime] :=
  {A : Matrix (Fin n) (Fin n) (ZMod p) // IsNilpotent A ∧ A.rank = r}

private theorem spec_count (p n r : ℕ) [Fact p.Prime] :
    Nat.card (NilFiber p n r) = MathlibExt.gaussBinom p n r *
      ∏ i ∈ Finset.range r, (p ^ (n - 1) - p ^ i) := by
  have h := (natCard_isNilpotent_rank (ZMod p) n r).2
  rw [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at h
  exact h

example : Nat.card (NilFiber 2 3 1) = 21 := by rw [spec_count]; decide
example : Nat.card (NilFiber 2 3 2) = 42 := by rw [spec_count]; decide
example : Nat.card (NilFiber 3 2 1) = 8 := by rw [spec_count]; decide
example : Nat.card (NilFiber 3 0 0) = 1 := by rw [spec_count]; decide
example : Nat.card (NilFiber 2 3 3) = 0 := by rw [spec_count]; decide
example : Nat.card (NilFiber 3 2 3) = 0 := by rw [spec_count]; decide

example : Nat.card (NilFiber 2 3 1) = Nat.card {B : Matrix (Fin 3) (Fin 2) (ZMod 2) //
    B.rank = 1} := (natCard_isNilpotent_rank (ZMod 2) 3 1).1

-- On 2×2 matrices nilpotence is equivalent to A²=0. Enumerate the four entries directly:
-- exactly three binary matrices have square zero and rank one.
private abbrev Bits := Fin 4 → ZMod 2

private abbrev squareZero (x : Bits) : Prop :=
  x 0 * x 0 + x 1 * x 2 = 0 ∧ x 0 * x 1 + x 1 * x 3 = 0 ∧
    x 2 * x 0 + x 3 * x 2 = 0 ∧ x 2 * x 1 + x 3 * x 3 = 0

example : (Finset.univ.filter fun x : Bits =>
    squareZero x ∧ x ≠ 0 ∧ x 0 * x 3 = x 1 * x 2).card = 3 := by decide

end Matrix
