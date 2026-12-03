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
-/

@[expose] public section

open Matrix MathlibExt.Probability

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

end DomainsTest.Biology.Omics.ConfoundedGLMEstimation
