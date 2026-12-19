/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.TraceNormAffinity
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix
open scoped ComplexOrder MatrixOrder

namespace TraceNormAffinityTest

-- Specializing to states gives the bound with squared trace distance on the unit scale.
example {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h₁ : A.trace = 1) (h₂ : B.trace = 1) :
    ((CFC.abs (A - B)).trace.re / 2) ^ 2 + (CFC.sqrt A * CFC.sqrt B).trace.re ^ 2 ≤ 1 := by
  have h := ha.trace_norm_sq_add_four_affinity_sq_le hb
  rw [trace_add, h₁, h₂] at h
  norm_num at h
  linarith only [h]

private abbrev Two := Matrix (Fin 2) (Fin 2) ℂ
private noncomputable def P : Two := !![1, 0; 0, 0]
private noncomputable def Q : Two := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

-- For these noncommuting pure states the two terms on the left are 2 and 1,
-- respectively, so the bound is strict: 3 < 4.
example : P * Q ≠ Q * P ∧ (CFC.abs (P - Q)).trace.re ^ 2 = 2 ∧
    (CFC.sqrt P * CFC.sqrt Q).trace.re = 1 / 2 ∧ (P + Q).trace.re ^ 2 = 4 := by
  have ph : Pᴴ = P := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [P]
  have qh : Qᴴ = Q := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q]
  have pp : P * P = P := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply, Fin.sum_univ_two]
  have qq : Q * Q = Q := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hp : P.PosSemidef := by simpa only [ph, pp] using posSemidef_self_mul_conjTranspose P
  have hq : Q.PosSemidef := by simpa only [qh, qq] using posSemidef_self_mul_conjTranspose Q
  have hdist : (P - Q)ᴴ * (P - Q) = (1 / 2 : ℝ) • (1 : Two) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.ext_iff]
  let r := Real.sqrt (1 / 2 : ℝ)
  have hr : r * r = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have habs : CFC.abs (P - Q) = r • (1 : Two) := by
    apply CFC.sqrt_unique _ (smul_nonneg hr₀ zero_le_one)
    change (r • (1 : Two)) * (r • 1) = (P - Q)ᴴ * (P - Q)
    rw [hdist, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hr, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he
    have h := congrArg (fun T : Two ↦ T 0 1) he
    norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_two] at h
  · rw [habs, trace_smul, trace_one]
    norm_num [Complex.real_smul]
    nlinarith only [hr]
  · rw [CFC.sqrt_unique pp hp.nonneg, CFC.sqrt_unique qq hq.nonneg]
    norm_num [P, Q, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  · norm_num [P, Q, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

-- Unequal traces and equality: taking A=4I and B=I in dimension one gives 9+16=25.
example :
    let B : Matrix (Fin 1) (Fin 1) ℂ := 1
    let A := (4 : ℝ) • B
    (CFC.abs (A - B)).trace.re ^ 2 + 4 * (CFC.sqrt A * CFC.sqrt B).trace.re ^ 2 =
      (A + B).trace.re ^ 2 := by
  intro B A
  have hp : 0 ≤ (2 : ℝ) • B := smul_nonneg (by norm_num) zero_le_one
  have hsq : ((2 : ℝ) • B) * ((2 : ℝ) • B) = A := by
    simp [A, B, smul_smul]
    norm_num
  have hd : 0 ≤ A - B := by
    rw [show A - B = (3 : ℝ) • B by dsimp [A]; module]
    exact smul_nonneg (by norm_num) zero_le_one
  rw [CFC.abs_of_nonneg (A - B) hd, CFC.sqrt_unique hsq hp]
  norm_num [A, B, CFC.sqrt_one, trace_add, trace_sub, trace_smul, Complex.real_smul]

end TraceNormAffinityTest
