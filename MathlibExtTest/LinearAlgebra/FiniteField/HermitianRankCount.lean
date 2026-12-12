/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.HermitianRankCount
import Mathlib.FieldTheory.Finite.GaloisField

namespace Matrix

private abbrev HermFiber (p n r : ℕ) [Fact p.Prime] :=
  {A : Matrix (Fin n) (Fin n) (GaloisField p 2) // (∀ i j, A j i ^ p = A i j) ∧ A.rank = r}

private theorem spec_count (p n r : ℕ) [Fact p.Prime] :
    Nat.card (HermFiber p n r) = MathlibExt.gaussBinom (p ^ 2) n r * (p ^ r.choose 2 *
      ∏ i ∈ Finset.range r, if Even i then p ^ (i + 1) - 1 else p ^ (i + 1) + 1) := by
  have h := natCard_hermitian_rank (ZMod p) (GaloisField p 2)
    (GaloisField.finrank p (by decide)) n r
  dsimp only at h
  rw [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at h
  exact h

-- Over F₄ the rank fibers in dimension two have sizes 1, 5, and 10.
example : Nat.card (HermFiber 2 2 1) = 5 := by rw [spec_count]; decide
example : Nat.card (HermFiber 2 2 2) = 10 := by rw [spec_count]; decide

-- Odd characteristic, the empty matrix, and an impossible rank.
example : Nat.card (HermFiber 3 2 2) = 60 := by rw [spec_count]; decide
example : Nat.card (HermFiber 2 0 0) = 1 := by rw [spec_count]; decide
example : Nat.card (HermFiber 3 2 3) = 0 := by rw [spec_count]; decide

-- Enumerate the 16 binary-coordinate Hermitian two-by-two matrices independently.
-- In F₄ = F₂[ω]/(ω²+ω+1), the norm of b+cω is b²+bc+c².
private def binaryDet (x : Fin 4 → ZMod 2) : ZMod 2 :=
  x 0 * x 3 - (x 1 ^ 2 + x 1 * x 2 + x 2 ^ 2)

example : (Finset.univ.filter fun x : Fin 4 → ZMod 2 => binaryDet x ≠ 0).card = 10 := by decide

end Matrix
