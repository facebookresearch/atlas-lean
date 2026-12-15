/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PolarNewtonSchulzOutsideBasin
import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialNormalization
import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialSpectralError
import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialSupport
import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialWorstCase

open Matrix Polynomial Set Filter
open scoped Topology

private def U : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
private def V : Matrix (Fin 2) (Fin 2) ℝ := 1

private theorem hU : Uᵀ * U = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [U, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

private theorem hV : Vᵀ * V = 1 := by simp [V]

section Frobenius

open scoped Matrix.Norms.Frobenius

private def input34 : Matrix (Fin 3) (Fin 2) ℝ := U * diagonal (![3, 4] : Fin 2 → ℝ) * Vᵀ

-- A 3×2 matrix with positive singular values 3 and 4 has Frobenius
-- norm 5, not its spectral norm 4. The normalization is applied to both.
example : ‖input34‖ = 5 ∧ (‖input34‖⁻¹ • input34).polarFactor = U * Vᵀ := by
  have hs (i : Fin 2) : 0 < (![3, 4] : Fin 2 → ℝ) i := by fin_cases i <;> norm_num
  have hsq : ‖input34‖ ^ (2 : ℕ) = 25 := by
    rw [input34, frobenius_sq_of_orthonormal_factors _ _ _ hU hV]
    norm_num [Fin.sum_univ_two]
  have hnorm : ‖input34‖ = 5 := by
    nlinarith [norm_nonneg input34]
  have hnz : input34 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    norm_num at hnorm
  refine ⟨hnorm, ?_⟩
  rw [(polarNewtonSchulz_normalized input34 hnz U V ![3, 4] hU hV rfl hs).2.1]
  exact polarFactor_compact_svd U V _ hU hV hs

end Frobenius

section Spectral

open scoped Matrix.Norms.L2Operator

private noncomputable def cubicMinusLinear : Polynomial ℝ := monomial 1 1 + C (-1)

private noncomputable def inputHalf : Matrix (Fin 3) (Fin 2) ℝ :=
  U * diagonal (![1, 1 / 2] : Fin 2 → ℝ) * Vᵀ

-- This step both loses a direction and makes another direction negative.
-- Keeping the sign (instead of taking the resulting singular values) is
-- essential to the exact error against the original polar factor.
example : ‖inputHalf.polarFactor - oddPolarPolynomialEval cubicMinusLinear inputHalf‖ = 11 / 8 := by
  have hs (i : Fin 2) : 0 < (![1, 1 / 2] : Fin 2 → ℝ) i := by fin_cases i <;> norm_num
  have h := oddPolarPolynomialEval_iterate_error cubicMinusLinear 1 inputHalf U V ![1, 1 / 2]
    hU hV rfl hs (by decide)
  simp only [Function.iterate_one] at h
  apply h.unique
  have hf : (fun i : Fin 2 => |1 - oddPolarScalarEval cubicMinusLinear (![1, 1 / 2] i)|) =
      ![1, 11 / 8] := by
    funext i
    fin_cases i <;> norm_num [cubicMinusLinear, oddPolarScalarEval]
  rw [hf]
  refine ⟨⟨1, rfl⟩, ?_⟩
  rintro _ ⟨i, hi⟩
  rw [← hi]
  fin_cases i <;> norm_num

-- Both extrema have the nonzero value two for p(x)=x on [1,3] in
-- rectangular size. This exercises an interval, not just a singleton.
example :
    let admissible : Set (Matrix (Fin 3) (Fin 2) ℝ) := {X |
      ∃ (U' : Matrix (Fin 3) (Fin 2) ℝ) (V' : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2 → ℝ),
        U'ᵀ * U' = 1 ∧ V'ᵀ * V' = 1 ∧ X = U' * diagonal s * V'ᵀ ∧
          ∀ i, s i ∈ Icc (1 : ℝ) 3}
    IsGreatest ((fun X => ‖X.polarFactor - oddPolarPolynomialEval (C 1) X‖) '' admissible) 2 := by
  dsimp only
  obtain ⟨e, hM, hx⟩ := oddPolarPolynomialEval_worst_case (m := 3) (n := 2) (C 1)
    (by decide) (by decide) (l := 1) (u := 3) (by norm_num) (by norm_num)
  have h₂ : IsGreatest ((fun x => |1 - oddPolarScalarEval (C 1) x|) '' Icc (1 : ℝ) 3) 2 := by
    refine ⟨⟨3, by norm_num, by norm_num [oddPolarScalarEval]⟩, ?_⟩
    rintro _ ⟨x, hx', rfl⟩
    have hlo := hx'.1
    have hhi := hx'.2
    simp only [oddPolarScalarEval, eval_C, mul_one]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rwa [hx.unique h₂] at hM

end Spectral

-- Dropping the zero slot leaves rank one, not two. The negative slot
-- counts toward rank just as a positive one does.
example : (U * diagonal (![0, -3 / 8] : Fin 2 → ℝ) * Vᵀ).rank = 1 := by
  classical
  rw [rank_orthonormal_factors_diagonal U V _ hU hV]
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨1, by norm_num⟩, ?_⟩
  rintro ⟨i, hi⟩
  apply Subtype.ext
  fin_cases i
  · exact (hi (by norm_num)).elim
  · rfl

-- The rank-zero branch is meaningful even on a nonsquare space.
example (q : Polynomial ℝ) (k : ℕ) :
    (0 : Matrix (Fin 3) (Fin 2) ℝ).polarFactor = (oddPolarPolynomialEval q)^[k] 0 := by
  simp

-- The sufficient interval is not necessary, and not every outside start
-- works. The theorem checks the specified radical and the other limit.
example : (polarNewtonSchulzScalar^[2]) polarNewtonSchulzOutsideRoot = 1 := by
  have h := polarNewtonSchulzOutsideRoot_spec.2
  have hfirst : polarNewtonSchulzScalar polarNewtonSchulzOutsideRoot = -2 := by
    unfold polarNewtonSchulzScalar
    linarith only [h]
  rw [Function.iterate_succ_apply', Function.iterate_one, hfirst]
  norm_num [polarNewtonSchulzScalar]

example : Tendsto (fun k : ℕ => (polarNewtonSchulzScalar^[k]) (9 / 5))
    atTop (𝓝 (-1 : ℝ)) := polarNewtonSchulzScalar_outside_basin.2
