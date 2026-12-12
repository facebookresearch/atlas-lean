/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.HermitianPropertyL
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix Polynomial Complex

namespace MathlibExtTest.LinearAlgebra.Matrix.HermitianPropertyL

-- A complex off-diagonal coupling of two diagonal levels has no affine spectral pairing,
-- unless the two levels coincide or the coupling vanishes.
example (x y : ℝ) (z : ℂ) : let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![x, y]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, z; star z, 0]
    (∃ a b : Fin 2 → ℝ, A.charpoly = ∏ i, (X - C (a i : ℂ)) ∧
      B.charpoly = ∏ i, (X - C (b i : ℂ)) ∧ ∀ t : ℝ,
        (A + (t : ℂ) • B).charpoly = ∏ i, (X - C ((a i : ℂ) + (t : ℂ) * b i))) ↔
      x = y ∨ z = 0 := by
  intro A B
  have hA : A.IsHermitian := isHermitian_diagonal_iff.mpr fun i ↦ by
    fin_cases i <;> simp [IsSelfAdjoint]
  have hB : B.IsHermitian := IsHermitian.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [B]
  rw [← hA.commute_iff_propertyL hB]
  constructor
  · intro h
    have hxy := congrFun (congrFun h.eq 0) 1
    change (diagonal ![(x : ℂ), (y : ℂ)] * B) 0 1 = (B * diagonal ![(x : ℂ), (y : ℂ)]) 0 1 at hxy
    rw [diagonal_mul, mul_diagonal] at hxy
    change (x : ℂ) * z = z * y at hxy
    have hh : ((x : ℂ) - y) * z = 0 := by linear_combination hxy
    exact (mul_eq_zero.mp hh).imp_left fun h ↦ Complex.ofReal_inj.mp (sub_eq_zero.mp h)
  · rintro (rfl | rfl)
    · change diagonal _ * B = B * diagonal _
      ext i j; rw [diagonal_mul, mul_diagonal]; fin_cases i <;> fin_cases j <;> simp [B, mul_comm]
    · have hb : B = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
      rw [hb]; exact Commute.zero_right _

-- With labels 0+t and 2−t the branches cross at t=1. The double root is retained, rather
-- than lost in a set-valued statement. Neither the labels nor their pairing change at the crossing.
example : let a : Fin 2 → ℝ := ![0, 2]
    let b : Fin 2 → ℝ := ![1, -1]
    let A := diagonal (fun i ↦ (a i : ℂ))
    let B := diagonal (fun i ↦ (b i : ℂ))
    (∀ t : ℝ, (A + (t : ℂ) • B).charpoly =
      ∏ i, (X - C ((a i : ℂ) + (t : ℂ) * b i))) ∧ (A + B).charpoly = (X - C 1) ^ 2 := by
  intro a b A B
  have h (t : ℝ) : (A + (t : ℂ) • B).charpoly =
      ∏ i, (X - C ((a i : ℂ) + (t : ℂ) * b i)) := by
    dsimp only [A, B]; rw [← diagonal_smul, diagonal_add, charpoly_diagonal]; rfl
  refine ⟨h, ?_⟩
  have hc (i : Fin 2) : (a i : ℂ) + (1 : ℂ) * b i = 1 := by
    fin_cases i <;> norm_num [a, b]
  simpa only [Complex.ofReal_one, one_smul, hc, Fin.prod_univ_two, sq] using h 1

end MathlibExtTest.LinearAlgebra.Matrix.HermitianPropertyL
