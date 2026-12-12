/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.KabschUmeyama
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix Finset

namespace KabschUmeyamaTest

private abbrev Two := Matrix (Fin 2) (Fin 2) ℝ
private def reflection : Two := diagonal ![1, -1]

private lemma reflection_orth : reflection ∈ orthogonalGroup _ ℝ := by
  rw [mem_orthogonalGroup_iff, reflection, diagonal_transpose, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> norm_num

-- The supplied right basis reverses orientation. The corrected rotation is the identity;
-- dropping the determinant constraint gives a reflection with trace 4+b instead of 4-b.
-- At b=0 the input is singular and correcting orientation costs nothing.
example (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 4) :
    let M : Two := diagonal ![4, -b]
    IsGreatest {r : ℝ | ∃ R ∈ specialOrthogonalGroup (Fin 2) ℝ, (R * M).trace = r} (4 - b) ∧
    ((1 : Two) * M).trace = 4 - b ∧ reflection.det = -1 ∧ (reflection * M).trace = 4 + b := by
  intro M
  let s : Fin 2 → ℝ := ![4, b]
  have hpos (i : Fin 2) : 0 ≤ s i := by fin_cases i <;> simp [s, hb]
  have hs : Antitone s := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [s] at *
    exact hb'
  have hM : M = (1 : Two) * diagonal s * reflectionᵀ := by
    dsimp only [M]
    rw [Matrix.one_mul, reflection, diagonal_transpose, diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [s]
  have h := kabsch_umeyama_trace_maximum M 1 reflection s (one_mem _) reflection_orth hpos hs hM
  have hdet : reflection.det = -1 := by norm_num [reflection, det_diagonal, Fin.prod_univ_two]
  have hv : (∑ i, s i) - (1 - ((1 : Two) * reflection).det) * s (Fin.last 1) = 4 - b := by
    rw [Matrix.one_mul, hdet]
    simp [s, Fin.sum_univ_two, Fin.last]
    ring
  refine ⟨hv ▸ h.2, ?_, hdet, ?_⟩
  · simp [M, trace_diagonal, Fin.sum_univ_two, sub_eq_add_neg]
  · simp [reflection, M, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two]

-- In the positive-determinant case the given rotation attains the full singular sum.
example (W : Two) (hW : W ∈ specialOrthogonalGroup (Fin 2) ℝ) :
    let M := diagonal (![3, 1] : Fin 2 → ℝ) * Wᵀ
    IsGreatest {r : ℝ | ∃ R ∈ specialOrthogonalGroup (Fin 2) ℝ, (R * M).trace = r} 4 ∧
      (W * M).trace = 4 := by
  intro M
  obtain ⟨ho, hd⟩ := mem_specialOrthogonalGroup_iff.mp hW
  have hs : Antitone (![3, 1] : Fin 2 → ℝ) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at *
  have h := kabsch_umeyama_trace_maximum M 1 W ![3, 1] (one_mem _) ho
    (by intro i; fin_cases i <;> norm_num) hs (by simp [M])
  simpa [hd, Fin.sum_univ_two, show (3 : ℝ) + 1 = 4 by norm_num] using And.intro h.2 h.1.2

end KabschUmeyamaTest
