/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.AlternatingRankCount
import Mathlib.Algebra.Field.ZMod

namespace Matrix

open MathlibExt

private abbrev Fiber (K : Type*) [Field K] (n k : ℕ) :=
  {A : Matrix (Fin n) (Fin n) K // ((∀ i, A i i = 0) ∧ A.transpose = -A) ∧ A.rank = k}

private theorem count_prime (q : ℕ) [Fact q.Prime] (n r : ℕ) :
    Nat.card (Fiber (ZMod q) n (2 * r)) = gaussBinom q n (2 * r) *
      (q ^ (r * (r - 1)) * ∏ i ∈ Finset.range r, (q ^ (2 * i + 1) - 1)) := by
  have h := natCard_alternating_rank_two_mul (ZMod q) n r
  rwa [Nat.card_eq_fintype_card (α := ZMod q), ZMod.card] at h

-- In characteristic two the rank-two and nonsingular fibers account for 35+28 of 64 matrices.
example : Nat.card (Fiber (ZMod 2) 4 2) = 35 ∧ Nat.card (Fiber (ZMod 2) 4 4) = 28 :=
  ⟨(count_prime 2 4 1).trans (by decide), (count_prime 2 4 2).trans (by decide)⟩

-- In odd characteristic, every nonzero alternating three-by-three matrix has rank two.
example : Nat.card (Fiber (ZMod 3) 3 2) = 26 := (count_prime 3 3 1).trans (by decide)

example (K : Type*) [Field K] [Finite K] : Nat.card (Fiber K 5 3) = 0 :=
  natCard_alternating_rank_two_mul_add_one K 5 1

-- The empty matrix has rank zero, and ranks beyond the ambient dimension are impossible.
example : Nat.card (Fiber (ZMod 3) 0 0) = 1 ∧ Nat.card (Fiber (ZMod 3) 3 4) = 0 :=
  ⟨(count_prime 3 0 0).trans (by decide), (count_prime 3 3 2).trans (by decide)⟩

-- Among the 16 binary two-by-two matrices, eight obey the transpose equation but only two
-- also have zero diagonal. Thus dropping the diagonal condition would count a different set.
example : (Finset.univ.filter fun A : Matrix (Fin 2) (Fin 2) (ZMod 2) =>
    A.transpose = -A).card = 8 ∧
    (Finset.univ.filter fun A : Matrix (Fin 2) (Fin 2) (ZMod 2) =>
      (∀ i, A i i = 0) ∧ A.transpose = -A).card = 2 := by decide

end Matrix
