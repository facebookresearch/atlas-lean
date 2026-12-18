/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.SecondMomentDecoding

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the second-moment matrix and linear decodability

* The activity matrix `U = [[1, 2], [3, 4]]` (two conditions, two channels) has second-moment
  matrix `[[5/2, 11/2], [11/2, 25/2]]`, and for the feature `f = (1, -1)` the best read-out
  quotient is `P fᵀ G f = 8`.
* A sign `±1` with probability `1/2` each has mean `0` and variance `1`, so it satisfies the
  hypotheses of the encoding-model and isotropic-noise results: features `M = (1, 2)ᵀ` with
  such a weight have expected second moment `M Mᵀ`, and against such noise the best read-out
  ratio of `U = (3)` and `f = (1)` is `9`.
* The diagonal matrix `diag(2, 3)` is `M Mᵀ` for `M = diag(√2, √3)`, and two uncorrelated signs
  as the weights of the features `M` give the expected second moment `diag(2, 3)`.
-/

namespace DomainsTest.Biology.Neuroscience.SecondMomentDecoding

open Matrix MeasureTheory ProbabilityTheory Domains.Biology.Neuroscience.SecondMomentDecoding

private def U : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 4]

example : secondMomentMatrix U = !![5 / 2, 11 / 2; 11 / 2, 25 / 2] := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [secondMomentMatrix, U, Matrix.mul_apply, Fin.sum_univ_two, Function.swap,
      vecHead, vecTail]

example :
    IsGreatest {x | ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
        x = (v ⬝ᵥ (Uᵀ * vecMulVec ![1, -1] ![1, -1] * U) *ᵥ v) / (v ⬝ᵥ v)} 8 := by
  convert isGreatest_readout_quotient U ![1, -1] using 1
  norm_num [secondMomentMatrix, U, Matrix.mul_apply, Fin.sum_univ_two, dotProduct, mulVec,
    Function.swap, vecHead, vecTail]

/-! ### A sign with probability `1/2` each -/

private noncomputable def μ : Measure (Fin 2) := (2 : ENNReal)⁻¹ • Measure.count

private instance isProbabilityMeasure_μ : IsProbabilityMeasure μ := by
  constructor
  simpa [μ] using ENNReal.inv_mul_cancel (by norm_num : (2 : ENNReal) ≠ 0)
    (by simp : (2 : ENNReal) ≠ ⊤)

/-- The `1 × 1` random matrix `(±1)`. -/
private def sign (ω : Fin 2) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => if ω = 0 then 1 else -1

private theorem integral_sign (a j : Fin 1) : ∫ ω, sign ω a j ∂μ = 0 := by
  simp [μ, integral_smul_measure, integral_count, sign, Fin.sum_univ_two]

private theorem covariance_sign (a b c d : Fin 1) :
    cov[fun ω => sign ω a b, fun ω => sign ω c d; μ] = 1 := by
  norm_num [covariance, μ, integral_smul_measure, integral_count, sign, Fin.sum_univ_two]

private def M : Matrix (Fin 2) (Fin 1) ℝ := !![1; 2]

example : ∫ ω, secondMomentMatrix (M * sign ω) 0 1 ∂μ = 2 := by
  have hcov (j a b : Fin 1) :
      cov[fun ω => sign ω a j, fun ω => sign ω b j; μ] = (1 : Matrix (Fin 1) (Fin 1) ℝ) a b := by
    rw [Subsingleton.elim a b, one_apply_eq]
    exact covariance_sign b j b j
  rw [(integral_secondMomentMatrix_mul M (fun _ _ => MemLp.of_discrete) integral_sign hcov).2]
  norm_num [M, Matrix.mul_apply]

example :
    IsGreatest {x | ∃ v : Fin 1 → ℝ, v ≠ 0 ∧
        x = (v ⬝ᵥ ((!![3] : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * vecMulVec ![1] ![1] * !![3]) *ᵥ v) /
          ∫ ω, v ⬝ᵥ ((sign ω)ᵀ * vecMulVec ![1] ![1] * sign ω) *ᵥ v ∂μ} 9 := by
  have h := (isGreatest_readout_noise_ratio !![3] ![1] (fun _ _ => MemLp.of_discrete)
    integral_sign (σ := 1) (fun i j => by rw [one_pow]; exact covariance_sign i j i j)
    (fun i j k l hne => absurd (by simp [Subsingleton.elim i k, Subsingleton.elim j l]) hne)).2
  convert h using 1
  norm_num [secondMomentMatrix, Matrix.mul_apply, dotProduct, mulVec, Function.swap, vecHead]

/-! ### A diagonal positive semidefinite matrix -/

/-- The uniform probability on four outcomes. -/
private noncomputable def ν : Measure (Fin 4) := (4 : ENNReal)⁻¹ • Measure.count

private instance isProbabilityMeasure_ν : IsProbabilityMeasure ν := by
  constructor
  simpa [ν] using ENNReal.inv_mul_cancel (by norm_num : (4 : ENNReal) ≠ 0)
    (by simp : (4 : ENNReal) ≠ ⊤)

/-- Two uncorrelated signs `±1`, as the weights of two features in one channel. -/
private def signs (ω : Fin 4) : Matrix (Fin 2) (Fin 1) ℝ :=
  fun a _ => ![![1, 1, -1, -1], ![1, -1, 1, -1]] a ω

private theorem integral_signs (a j) : ∫ ω, signs ω a j ∂ν = 0 := by
  fin_cases a <;> simp [ν, integral_smul_measure, integral_count, signs, Fin.sum_univ_four]

private theorem covariance_signs (j a b) :
    cov[fun ω => signs ω a j, fun ω => signs ω b j; ν] = (1 : Matrix (Fin 2) (Fin 2) ℝ) a b := by
  fin_cases a <;> fin_cases b <;>
    norm_num [covariance, ν, integral_smul_measure, integral_count, signs, Fin.sum_univ_four]

private theorem diag_posSemidef : (diagonal ![2, 3] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
  PosSemidef.diagonal fun c => by fin_cases c <;> norm_num

example : (diagonal ![2, 3] : Matrix (Fin 2) (Fin 2) ℝ) =
    (1 * diagonal fun c => Real.sqrt (![2, 3] c)) *
      (1 * diagonal fun c => Real.sqrt (![2, 3] c))ᵀ :=
  ((posSemidef_eq_integral_secondMomentMatrix diag_posSemidef (fun _ _ => MemLp.of_discrete)
    integral_signs covariance_signs).2 1 ![2, 3] (by simp) (by simp)).2.1

example : ∫ ω, secondMomentMatrix ((1 * diagonal fun c => Real.sqrt (![2, 3] c)) * signs ω)
    1 1 ∂ν = 3 := by
  rw [((posSemidef_eq_integral_secondMomentMatrix diag_posSemidef (fun _ _ => MemLp.of_discrete)
    integral_signs covariance_signs).2 1 ![2, 3] (by simp) (by simp)).2.2]
  simp

end DomainsTest.Biology.Neuroscience.SecondMomentDecoding
