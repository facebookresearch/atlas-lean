/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ConfoundedGLMEstimation

/-!
# Tests for GCATE estimation

The Gaussian log-likelihood of one observation, the bounded parameter sets of the Gaussian and
Poisson families, and step 2 of GCATE on the condensed singular value decomposition
`diag(6, 0) = √4 · e₀ · 3 · e₀ᵀ`.

Steps 1 and 3 on one sample and one gene, for the unit-variance Gaussian family with
`R_C = [-1, 1]`: feasible and infeasible points of both problems (with the intercept design
`P_X = 1`, and with the singular design `X = 0`, where `P_X = 0`), the step-3 objective at a
point, and global minimizers `θ̂ = 1` of both problems for the response `y = 1`.
-/

@[expose] public section

open Matrix MathlibExt.Probability MathlibExt.Probability.Statistics.LinearModel

namespace DomainsTest.Biology.Omics.ConfoundedGLMEstimation

open Domains.Biology.Omics.ConfoundedGLM

/-- Unit-variance Gaussian, one observation `y = 3` at `θ = 2`: `L = -(3 · 2 - 2²/2) = -4`. -/
example : negLogLik (gaussianFamily 1 one_ne_zero) !![3] !![2] = -4 := by
  simp [negLogLik, RegularExpFamily.logLik, gaussianFamily]
  norm_num

/-- For the Gaussian and Poisson families `R_C = [-C, C]`. -/
example (C : ℝ) : boundedDomain (gaussianFamily 1 one_ne_zero) C = Set.Icc (-C) C :=
  boundedDomain_eq_Icc_of_domain_eq_univ rfl C

example (C : ℝ) : boundedDomain poissonFamily C = Set.Icc (-C) C :=
  boundedDomain_eq_Icc_of_domain_eq_univ rfl C

/-- A condensed singular value decomposition of `E = diag(6, 0)` (`n = p = 2`, `r = 1`). -/
theorem svd_example :
    IsCondensedSVD (!![6, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) !![1; 0] ![3] !![1; 0] := by
  have h4 : √((2 : ℕ) * (2 : ℕ) : ℝ) = 2 := by
    rw [show ((2 : ℕ) * (2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, fun k => by fin_cases k; norm_num, ?_⟩
  · ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]
  · ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]
  · rw [h4]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [vecMul, dotProduct]

/-- Step 2 reproduces `E` from the decomposition. -/
example : latentFactorEstimate (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) ![3] *
    (latentCoefEstimate (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) ![3])ᵀ = !![6, 0; 0, 0] :=
  latentFactorEstimate_mul_transpose svd_example

/-! ### Steps 1 and 3 on one sample and one gene -/

theorem boundedDomain_gaussian (C : ℝ) :
    boundedDomain (gaussianFamily 1 one_ne_zero) C = Set.Icc (-C) C :=
  boundedDomain_eq_Icc_of_domain_eq_univ rfl C

/-- The intercept design `X = 1` projects onto everything: `P_X = 1`. -/
theorem hatMatrix_one : hatMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  rw [hatMatrix, olsMatrix_eq]
  simp

/-- The negative log-likelihood of one unit-variance Gaussian observation `y` at `θ`. -/
theorem negLogLik_one (y : ℝ) (Θ : Matrix (Fin 1) (Fin 1) ℝ) :
    negLogLik (gaussianFamily 1 one_ne_zero) !![y] Θ = Θ 0 0 ^ 2 / 2 - y * Θ 0 0 := by
  simp [negLogLik, RegularExpFamily.logLik, gaussianFamily]

/-- Step 1: `θ = x F + w γ = 1/2 ∈ [-1, 1]` with `w = 0` is feasible. -/
example :
    IsJointMLEFeasible (gaussianFamily 1 one_ne_zero) 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) !![1 / 2] 0
      !![5] := by
  refine ⟨fun i j => ?_, Matrix.mul_zero _⟩
  rw [boundedDomain_gaussian]
  fin_cases i
  fin_cases j
  norm_num [naturalParamMatrix, Function.swap, vecHead]

/-- Step 1: with `P_X = 1` a nonzero latent factor `w = 1` violates `P_X W = 0`. -/
example :
    ¬ IsJointMLEFeasible (gaussianFamily 1 one_ne_zero) 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) !![0]
      !![1] !![0] := by
  rintro ⟨-, h⟩
  rw [hatMatrix_one, Matrix.one_mul] at h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00

/-- Step 1: `θ = 2` lies outside `R_C = [-1, 1]`. -/
example :
    ¬ IsJointMLEFeasible (gaussianFamily 1 one_ne_zero) 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) !![2] 0
      !![0] := by
  rintro ⟨h, -⟩
  have h00 := h 0 0
  rw [boundedDomain_gaussian] at h00
  norm_num [naturalParamMatrix] at h00

/-- Step 1 with the singular design `X = 0`: `P_X = 0`, so `P_X W = 0` holds for every `W`, and
`θ = w γ = 1/2` is feasible. -/
example :
    IsJointMLEFeasible (gaussianFamily 1 one_ne_zero) 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) !![0] !![1]
      !![1 / 2] := by
  refine ⟨fun i j => ?_, by rw [hatMatrix, Matrix.zero_mul, Matrix.zero_mul]⟩
  rw [boundedDomain_gaussian]
  fin_cases i
  fin_cases j
  norm_num [naturalParamMatrix, Function.swap, vecHead]

/-- Step 1 for `y = 1`: `θ̂ = 1` (`F̂ = 1`, `Ŵ₀ = 0`) minimizes `L(θ) = θ² / 2 - θ` over the
feasible set, so it is a joint maximum likelihood estimate. -/
theorem jointMLE_example :
    IsJointMLE (gaussianFamily 1 one_ne_zero) 1 !![1] (1 : Matrix (Fin 1) (Fin 1) ℝ) !![1]
      (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 := by
  have h1 : naturalParamMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) !![1] (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := by
    simp [naturalParamMatrix]
  refine ⟨⟨fun i j => ?_, Matrix.mul_zero _⟩, fun Fh W G _ => ?_⟩
  · rw [boundedDomain_gaussian]
    fin_cases i
    fin_cases j
    norm_num [naturalParamMatrix, Function.swap, vecHead]
  · rw [negLogLik_one, negLogLik_one, h1]
    nlinarith [sq_nonneg (naturalParamMatrix 1 Fh W G 0 0 - 1)]

/-- Step 1 for `y = 1`: the feasible `θ = 0` is not a minimizer, since `θ = 1` does better. -/
example :
    ¬ IsJointMLE (gaussianFamily 1 one_ne_zero) 1 !![1] (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
      (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 := by
  rintro ⟨-, h⟩
  have h2 := h !![1] 0 0 jointMLE_example.1
  rw [negLogLik_one, negLogLik_one] at h2
  norm_num [naturalParamMatrix] at h2

/-- Step 3 with `Γ̂ = 1`: `P_Γ̂ = 1`, so feasibility forces `B = 0`; `Z = 1/2` gives
`θ = 1/2 ∈ [-1, 1]`. -/
example :
    IsDirectEffectFeasible (gaussianFamily 1 one_ne_zero) 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 !![1 / 2] := by
  refine ⟨fun i j => ?_, Matrix.mul_zero _⟩
  rw [boundedDomain_gaussian]
  fin_cases i
  fin_cases j
  norm_num [naturalParamMatrix, Function.swap, vecHead]

/-- Step 3 with `Γ̂ = 1`: the direct effect `B = 1` violates `P_Γ̂ B = 0`. -/
example :
    ¬ IsDirectEffectFeasible (gaussianFamily 1 one_ne_zero) 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) !![1] (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rintro ⟨-, h⟩
  rw [hatMatrix_one, Matrix.one_mul] at h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00

/-- The step-3 objective at `θ = x b + z γ = 2` for `y = 3`, `λ = 2` and `b = 1`:
`L = -(3 · 2 - 2² / 2) = -4`, plus the penalty `2 · |1| = 2`. -/
example :
    penalizedNegLogLik (gaussianFamily 1 one_ne_zero) !![3] (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 2 !![1] !![1] = -2 := by
  rw [penalizedNegLogLik, negLogLik_one]
  norm_num [naturalParamMatrix, Function.swap, vecHead]

/-- Step 3 for `y = 1`, `Γ̂ = 1` and `λ = 1`: `B̂ = 0` and `Ẑ = 1` minimize
`L(θ) + λ |b| = θ² / 2 - θ + |b|` over the feasible set. -/
example :
    IsDirectEffectEstimate (gaussianFamily 1 one_ne_zero) 1 !![1] (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 !![1] := by
  have h1 : naturalParamMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 !![1]
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := by
    simp [naturalParamMatrix]
  refine ⟨⟨fun i j => ?_, Matrix.mul_zero _⟩, fun B Z _ => ?_⟩
  · rw [boundedDomain_gaussian]
    fin_cases i
    fin_cases j
    norm_num [naturalParamMatrix, Function.swap, vecHead]
  · rw [penalizedNegLogLik, penalizedNegLogLik, negLogLik_one, negLogLik_one, h1]
    simp only [Fin.sum_univ_one, Matrix.zero_apply, abs_zero, mul_zero, add_zero, one_mul]
    nlinarith [sq_nonneg (naturalParamMatrix 1 B Z 1 0 0 - 1), abs_nonneg (B 0 0)]

end DomainsTest.Biology.Omics.ConfoundedGLMEstimation
