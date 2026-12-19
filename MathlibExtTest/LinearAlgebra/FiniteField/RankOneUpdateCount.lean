/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.RankOneUpdateCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Matrix

private noncomputable abbrev Count {K : Type*} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (p : ℕ → Prop) := Nat.card {E : Matrix (Fin m) (Fin n) K // E.rank = 1 ∧ p (A + E).rank}

private theorem field_card (q : ℕ) [NeZero q] : Nat.card (ZMod q) = q := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

-- A genuinely rectangular example: at rank one, the 21 binary updates split as 12, 1, and 8.
example (A : Matrix (Fin 2) (Fin 3) (ZMod 2)) (hr : A.rank = 1) :
    Count A (· = 2) = 12 ∧ Count A (fun s => s + 1 = 1) = 1 ∧ Count A (· = 1) = 8 := by
  have h := natCard_rank_one_updates A
  dsimp only at h
  rw [hr, field_card] at h
  exact h

-- There are 32 rank-one updates of an invertible ternary two-by-two matrix: 12 lower the rank.
example (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hr : A.rank = 2) :
    Count A (· = 3) = 0 ∧ Count A (fun s => s + 1 = 2) = 12 ∧ Count A (· = 2) = 20 := by
  have h := natCard_rank_one_updates A
  dsimp only at h
  rw [hr, field_card] at h
  exact h

-- At rank zero all updates raise the rank; none have a rank one below zero.
example : Count (0 : Matrix (Fin 1) (Fin 2) (ZMod 3)) (· = 1) = 8 := by
  have h := (natCard_rank_one_updates (0 : Matrix (Fin 1) (Fin 2) (ZMod 3))).1
  rw [rank_zero, field_card] at h
  exact h

example : Count (0 : Matrix (Fin 0) (Fin 2) (ZMod 2)) (· = 1) = 0 := by
  have h := (natCard_rank_one_updates (0 : Matrix (Fin 0) (Fin 2) (ZMod 2))).1
  rw [rank_zero, field_card] at h
  exact h

-- Direct kernel enumeration for A = diag(1,0): test the determinant and the zero matrix
-- on all 16 possible updates. A nonzero singular two-by-two matrix has rank one.
private def binRank (x : Fin 4 → ZMod 2) : ℕ :=
  if x = 0 then 0 else if x 0 * x 3 - x 1 * x 2 = 0 then 1 else 2

private def updated (x : Fin 4 → ZMod 2) (i : Fin 4) : ZMod 2 :=
  if i = 0 then x i + 1 else x i

private def binCount (s : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin 4 → ZMod 2 => binRank x = 1 ∧ binRank (updated x) = s).card

example : binCount 0 = 1 ∧ binCount 1 = 4 ∧ binCount 2 = 4 := by decide

end Matrix
