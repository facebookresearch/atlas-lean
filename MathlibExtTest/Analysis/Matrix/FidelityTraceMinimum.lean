/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.FidelityTraceMinimum
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix
open scoped ComplexOrder MatrixOrder

namespace FidelityTraceMinimumTest

-- If the inputs coincide, the unique minimizer is the identity, not an arbitrary scale of it.
example {n : ℕ} {A X : Matrix (Fin n) (Fin n) ℂ} (ha : A.PosDef) (hx : X.PosDef) :
    (A * X + A * X⁻¹).trace.re / 2 = (A + A).trace.re / 2 ↔ X = 1 := by
  have H := ha.fidelity_trace_minimum ha
  have hi := H.2.2 1 PosDef.one
  have hi' := hi.2.mp (by simp)
  have hval := hi.1.mpr (by simp)
  simp only [inv_one, mul_one] at hval
  rw [hval, (H.2.2 X hx).1, (H.2.2 X hx).2, ← hi']

private abbrev Two := Matrix (Fin 2) (Fin 2) ℂ
private noncomputable def A : Two := diagonal ![1, 4]
private noncomputable def G : Two := !![2, Complex.I; -Complex.I, 2]
private noncomputable def B : Two := !![8, 10 * Complex.I; -10 * Complex.I, 17]

-- This complex Hermitian example is genuinely noncommuting. Its exact minimum is 10,
-- attained at G, whereas evaluating the objective at the identity gives 15.
example :
    A * B ≠ B * A ∧ G * A * G = B ∧
      IsLeast {v : ℝ | ∃ X : Two, X.PosDef ∧ (A * X + B * X⁻¹).trace.re / 2 = v} 10 ∧
      (A + B).trace.re / 2 = 15 := by
  have ha : A.PosDef := posDef_diagonal_iff.mpr (by intro i; fin_cases i <;> norm_num)
  let z : Fin 2 → ℂ := ![1, -Complex.I]
  have hG : G = 1 + vecMulVec z (star z) := by
    apply Matrix.ext; intro i j
    simp only [Matrix.add_apply, vecMulVec_apply, Pi.star_apply]
    fin_cases i <;> fin_cases j <;> norm_num [G, z, Matrix.one_apply, Complex.ext_iff]
  have hg : G.PosDef := hG ▸ PosDef.one.add_posSemidef (posSemidef_vecMulVec_self_star z)
  have hric : G * A * G = B := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply]; simp only [A, mul_diagonal, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [G, B, Complex.ext_iff]
  have hb : B.PosDef := by
    have h := ha.conjTranspose_mul_mul_same (B := G) (mulVec_injective_iff_isUnit.mpr hg.isUnit)
    rwa [hg.isHermitian.eq, hric] at h
  have hinv : G * G⁻¹ = 1 := G.mul_nonsing_inv ((isUnit_iff_isUnit_det G).mp hg.isUnit)
  have hcost : (A * G + B * G⁻¹).trace.re / 2 = 10 := by
    rw [← hric, Matrix.mul_assoc (G * A) G G⁻¹, hinv, mul_one]
    rw [trace_add, trace_mul_comm G A]
    norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two, A, G, diagonal_mul]
  have H := ha.fidelity_trace_minimum hb
  have hval := ((H.2.2 G hg).1.mpr hric).symm.trans hcost
  refine ⟨?_, hric, hval ▸ H.1, ?_⟩
  · intro he
    have h := congrArg (fun M : Two ↦ (M 0 1).im) he
    norm_num [A, B, diagonal_mul, mul_diagonal] at h
  · norm_num [A, B, trace_add, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

end FidelityTraceMinimumTest
