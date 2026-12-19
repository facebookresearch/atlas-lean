/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.OrthostochasticTriangle
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix Finset

namespace OrthostochasticTriangleTest

private abbrev Sq := Matrix (Fin 3) (Fin 3) ℝ
private abbrev realizable (B : Sq) :=
  ∃ Q : Sq, Q ∈ orthogonalGroup (Fin 3) ℝ ∧ ∀ i j, Q i j ^ 2 = B i j

-- All three lengths are 1/3. They satisfy the ordinary triangle inequalities strictly,
-- so the uniform matrix has no real orthogonal realization.
example : ¬ realizable (of fun (_ _ : Fin 3) ↦ (1 / 3 : ℝ)) := by
  let B : Sq := of fun _ _ ↦ 1 / 3
  have hb : B ∈ doublyStochastic ℝ (Fin 3) := by
    rw [mem_doublyStochastic_iff_sum]
    norm_num [B, Fin.sum_univ_three]
  intro h
  have hn := (orthostochastic_fin_three_iff_triangle_eq hb).mp h
  have hl (i : Fin 3) : Real.sqrt (B i 0) * Real.sqrt (B i 1) = 1 / 3 :=
    Real.mul_self_sqrt (by norm_num [B])
  simp only [hl] at hn
  norm_num at hn

-- This strictly positive bistochastic matrix has lengths (4/9,2/9,2/9): it attains
-- the upper equality, rather than having disjoint column supports.
private noncomputable def upper : Sq :=
  !![4 / 9, 4 / 9, 1 / 9; 1 / 9, 4 / 9, 4 / 9; 4 / 9, 1 / 9, 4 / 9]

example : realizable upper := by
  have hb : upper ∈ doublyStochastic ℝ (Fin 3) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨?_, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [upper]
    · intro i; fin_cases i <;> norm_num [upper, Fin.sum_univ_three]
    · intro j; fin_cases j <;> norm_num [upper, Fin.sum_univ_three]
  apply (orthostochastic_fin_three_iff_triangle_eq hb).mpr
  right
  have h4 : Real.sqrt 4 = 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  norm_num [upper, Real.sqrt_div, h4]
  ring

-- The zero-length branch needs no division: (0,1/2,1/2) gives a real realization.
private noncomputable def lower : Sq := !![0, 0, 1; 1 / 2, 1 / 2, 0; 1 / 2, 1 / 2, 0]

example : realizable lower := by
  have hb : lower ∈ doublyStochastic ℝ (Fin 3) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨?_, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [lower]
    · intro i; fin_cases i <;> norm_num [lower, Fin.sum_univ_three]
    · intro j; fin_cases j <;> norm_num [lower, Fin.sum_univ_three]
  apply (orthostochastic_fin_three_iff_triangle_eq hb).mpr
  left
  norm_num [lower]

end OrthostochasticTriangleTest
