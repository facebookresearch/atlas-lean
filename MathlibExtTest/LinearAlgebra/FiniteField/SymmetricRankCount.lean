/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.SymmetricRankCount
import Mathlib.Algebra.Field.ZMod

namespace Matrix

private abbrev SymFiber (p n r : ℕ) [Fact p.Prime] :=
  {A : Matrix (Fin n) (Fin n) (ZMod p) // A.IsSymm ∧ A.rank = r}

private theorem spec_count (p n r : ℕ) [Fact p.Prime] :
    Nat.card (SymFiber p n r) = MathlibExt.gaussBinom p n r * (p ^ (r / 2 * (r / 2 + 1)) *
      ∏ i ∈ Finset.range ((r + 1) / 2), (p ^ (2 * i + 1) - 1)) := by
  have h := natCard_symmetric_rank (ZMod p) n r
  dsimp only at h
  rw [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at h
  exact h

-- Unrestricted binary symmetric matrices have ranks 0, 1, 2 in 1, 3, 4 cases.
example : Nat.card (SymFiber 2 2 0) = 1 := by rw [spec_count]; decide
example : Nat.card (SymFiber 2 2 1) = 3 := by rw [spec_count]; decide
example : Nat.card (SymFiber 2 2 2) = 4 := by rw [spec_count]; decide

example : Nat.card (SymFiber 3 2 2) = 18 := by rw [spec_count]; decide
example : Nat.card (SymFiber 3 3 3) = 468 := by rw [spec_count]; decide
example : Nat.card (SymFiber 3 0 0) = 1 := by rw [spec_count]; decide
example : Nat.card (SymFiber 2 2 3) = 0 := by rw [spec_count]; decide

-- Kernel enumeration of all eight matrices [[a,b],[b,c]], independent of the product formula.
example : (Finset.univ.filter fun x : Fin 3 → ZMod 2 => x 0 * x 2 - x 1 ^ 2 ≠ 0).card = 4 := by
  decide

end Matrix
