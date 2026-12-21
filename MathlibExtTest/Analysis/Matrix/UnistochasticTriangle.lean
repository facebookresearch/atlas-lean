/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.UnistochasticTriangle
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix Finset

namespace UnistochasticTriangleTest

private abbrev Sq (K : Type*) := Matrix (Fin 3) (Fin 3) K
private abbrev realizable (B : Sq ℝ) :=
  ∃ U : Sq ℂ, U ∈ unitaryGroup (Fin 3) ℂ ∧ ∀ i j, ‖U i j‖ ^ 2 = B i j
private noncomputable def impossible : Sq ℝ :=
  !![1 / 2, 1 / 2, 0; 1 / 2, 0, 1 / 2; 0, 1 / 2, 1 / 2]
private noncomputable def boundary : Sq ℝ := !![0, 0, 1; 1 / 2, 1 / 2, 0; 1 / 2, 1 / 2, 0]

-- Row and column sums are not enough: lengths (1/2,0,0) cannot form a triangle.
example : ¬ realizable impossible := by
  have hb : impossible ∈ doublyStochastic ℝ (Fin 3) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨?_, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [impossible]
    · intro i; fin_cases i <;> norm_num [impossible, Fin.sum_univ_three]
    · intro j; fin_cases j <;> norm_num [impossible, Fin.sum_univ_three]
  intro hr
  have h := ((unistochastic_fin_three_iff_triangle hb).mp hr).2
  norm_num [impossible] at h
  exact (not_le_of_gt (by positivity)) h

-- A non-permutation example where L₀ = 0 and L₁ = L₂ = 1/2: equality in the lower
-- triangle inequality still supplies a unitary.
example : realizable boundary := by
  have hb : boundary ∈ doublyStochastic ℝ (Fin 3) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨?_, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [boundary]
    · intro i; fin_cases i <;> norm_num [boundary, Fin.sum_univ_three]
    · intro j; fin_cases j <;> norm_num [boundary, Fin.sum_univ_three]
  apply (unistochastic_fin_three_iff_triangle hb).mpr
  norm_num [boundary, Real.mul_self_sqrt]

-- Transposition gives the row-oriented criterion. The three lengths now come from
-- columns i and the fixed rows 0,1, in contrast to the main theorem's orientation.
example (B : Sq ℝ) (hb : B ∈ doublyStochastic ℝ (Fin 3)) :
    let R := fun i ↦ Real.sqrt (B 0 i) * Real.sqrt (B 1 i)
    realizable B ↔ |R 1 - R 2| ≤ R 0 ∧ R 0 ≤ R 1 + R 2 := by
  intro R
  have transfer {C : Sq ℝ} (h : realizable C) : realizable Cᵀ := by
    obtain ⟨U, hu, hU⟩ := h
    have hu' : Uᴴ ∈ unitaryGroup (Fin 3) ℂ := Unitary.star_mem hu
    refine ⟨Uᴴ, hu', ?_⟩
    intro i j
    simpa only [conjTranspose_apply, norm_star, transpose_apply] using hU j i
  have ht : realizable B ↔ realizable Bᵀ := ⟨transfer, fun h ↦ by simpa using transfer h⟩
  exact ht.trans (unistochastic_fin_three_iff_triangle (transpose_mem_doublyStochastic_iff.mpr hb))

end UnistochasticTriangleTest
