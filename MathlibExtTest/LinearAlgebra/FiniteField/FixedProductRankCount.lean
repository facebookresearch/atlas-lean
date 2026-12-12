/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.FixedProductRankCount
import Mathlib.Algebra.Field.ZMod

namespace Matrix

private abbrev Fiber {K : Type*} [Field K] {m n : ℕ} (p : ℕ) (A : Matrix (Fin m) (Fin n) K)
    (b c : ℕ) := {B : Matrix (Fin n) (Fin p) K // B.rank = b ∧ (A * B).rank = c}

-- A binary rank-one map on a three-dimensional space kills six of the 42 ordered two-frames.
example (A : Matrix (Fin 1) (Fin 3) (ZMod 2)) (h : A.rank = 1) :
    Nat.card (Fiber 2 A 2 0) = 6 ∧ Nat.card (Fiber 2 A 2 1) = 36 := by
  have hq : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  constructor <;> rw [natCard_rank_eq_mul_rank_eq, h, hq] <;> decide

-- Sylvester's lower bound excludes c=0 if the left factor has trivial kernel and b=1.
example {K : Type*} [Field K] [Finite K] (A : Matrix (Fin 3) (Fin 2) K) (h : A.rank = 2) :
    Nat.card (Fiber 2 A 1 0) = 0 := by
  rw [natCard_rank_eq_mul_rank_eq, h]; simp

-- The unique rank-zero right matrix has zero product, even when there are no columns.
example {K : Type*} [Field K] [Finite K] {m n p : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    Nat.card (Fiber p A 0 0) = 1 := by
  rw [natCard_rank_eq_mul_rank_eq]; simp

example {K : Type*} [Field K] [Finite K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    Nat.card (Fiber 0 A 1 0) = 0 := by
  rw [natCard_rank_eq_mul_rank_eq]; simp

-- Independent enumeration of binary 3×2 matrices for the fixed row (1,1,0).
-- Two columns over 𝔽₂ are independent iff they are nonzero and different. Their images
-- under this fixed row both vanish iff the first two rows coincide.
private def twoFrame (B : Matrix (Fin 3) (Fin 2) (ZMod 2)) : Bool :=
  decide (B.col 0 ≠ 0 ∧ B.col 1 ≠ 0 ∧ B.col 0 ≠ B.col 1)

example : (Finset.univ.filter fun B : Matrix (Fin 3) (Fin 2) (ZMod 2) =>
    twoFrame B ∧ B 0 = B 1).card = 6 ∧
    (Finset.univ.filter fun B : Matrix (Fin 3) (Fin 2) (ZMod 2) =>
      twoFrame B ∧ B 0 ≠ B 1).card = 36 := by decide

end Matrix
