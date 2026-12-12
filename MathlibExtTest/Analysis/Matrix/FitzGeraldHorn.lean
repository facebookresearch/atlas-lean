/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.FitzGeraldHorn
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Matrix

-- A singular Gram matrix with zero entries; its quadratic form at (1,1,-1)
-- after taking positive entrywise powers is exactly 2^r - 2.
private abbrev A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 1; 0, 1, 1; 1, 1, 2]

private lemma hA : A.PosSemidef := by
  let G : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 1; 0, 1, 1]
  have h : Gᴴ * G = A := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [A, G, conjTranspose_apply]
  rw [← h]; exact posSemidef_conjTranspose_mul_self _

example (r : ℝ) (hr : 0 < r) : (A.map (fun a ↦ a ^ r)).PosSemidef ↔ 1 ≤ r := by
  constructor
  · intro h; by_contra! small
    have bound : (2 : ℝ) ^ r < 2 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) small
    have q := h.dotProduct_mulVec_nonneg (![1, 1, -1] : Fin 3 → ℝ)
    norm_num [A, dotProduct, mulVec, Fin.sum_univ_succ, Real.zero_rpow hr.ne'] at q
    linarith
  · intro cut
    apply hA.entrywise_rpow_of_nat_or_ge _ r (.inr ⟨hr.le, by norm_num; exact cut⟩)
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]

-- Below the order-five threshold of three, the positive integer exponent two still works.
example (B : Matrix (Fin 5) (Fin 5) ℝ) (hb : B.PosSemidef) (h : ∀ i j, 0 ≤ B i j) :
    (B.map (fun a ↦ a ^ (2 : ℝ))).PosSemidef :=
  hb.entrywise_rpow_of_nat_or_ge h _ (.inl ⟨2, by norm_num⟩)

-- At r = 0, even the zero matrix becomes the all-ones matrix, not the zero matrix.
example : (Matrix.of (fun _ _ : Fin 3 ↦ (1 : ℝ))).PosSemidef := by
  let Z : Matrix (Fin 3) (Fin 3) ℝ := 0
  have h := (PosSemidef.zero : Z.PosSemidef).entrywise_rpow_of_nat_or_ge (by simp) 0
    (.inl ⟨0, by simp⟩)
  simpa [Z, Matrix.map, Matrix.of] using h
