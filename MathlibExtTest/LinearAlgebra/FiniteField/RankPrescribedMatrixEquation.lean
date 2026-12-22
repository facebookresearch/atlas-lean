/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.RankPrescribedMatrixEquation
import Mathlib.Algebra.Field.ZMod

namespace Matrix

private noncomputable abbrev count {K : Type*} [Field K] {m n l : ℕ}
    (X : Matrix (Fin n) (Fin l) K) (Y : Matrix (Fin m) (Fin l) K) (r : ℕ) :=
  Nat.card {G : Matrix (Fin m) (Fin n) K // G * X = Y ∧ G.rank = r}

private theorem count_rank_zero (K : Type*) [Field K] (m n : ℕ) :
    Nat.card {D : Matrix (Fin m) (Fin n) K // D.rank = 0} = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨0, by simp⟩, ?_⟩
  intro D
  apply Subtype.ext
  apply Matrix.toLin'.injective
  have h := D.prop
  change Module.finrank K D.val.toLin'.range = 0 at h
  simpa only [map_zero, LinearMap.range_eq_bot] using Submodule.finrank_eq_zero.mp h

-- For a binary rank-one X with two rows, fixing its image pointwise leaves two rank-one G.
example {l : ℕ} (X : Matrix (Fin 2) (Fin l) (ZMod 2)) (hx : X.rank = 1) :
    count X X 1 = 2 := by
  classical
  rw [count, natCard_mul_eq_rank]
  simp only [hx, le_refl, and_self, ite_true, Nat.sub_self]
  rw [count_rank_zero, Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card]
  decide

-- The residual rank would truncate to zero here. There are still no solutions of rank zero.
example {l : ℕ} (X : Matrix (Fin 2) (Fin l) (ZMod 2)) (hx : X.rank = 1) :
    count X X 0 = 0 := by
  classical
  rw [count, natCard_mul_eq_rank]; simp [hx]

-- An incompatible prescribed product is impossible, regardless of the requested rank.
example {K : Type*} [Field K] {m n l : ℕ} (X : Matrix (Fin n) (Fin l) K)
    (Y : Matrix (Fin m) (Fin l) K) (h : ¬ X.mulVecLin.ker ≤ Y.mulVecLin.ker) (r : ℕ) :
    count X Y r = 0 := by classical simp [count, natCard_mul_eq_rank, h]

-- Independently enumerate the free second column of a binary matrix that fixes (1,0).
-- The determinant equals its lower entry; two choices give rank two and two give rank one.
example : (Finset.univ.filter fun z : Fin 2 → ZMod 2 => z 1 ≠ 0).card = 2 ∧
    (Finset.univ.filter fun z : Fin 2 → ZMod 2 => z 1 = 0).card = 2 := by decide

end Matrix
