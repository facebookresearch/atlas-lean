/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ConfoundedGLMSample

/-!
# Tests for random samples from the confounded GLM

The true natural parameters of a one-sample, one-gene example, and the sub-Gaussian condition:
a constant zero vector satisfies it for every `ν > 0`, while the constant vector `1` does not
satisfy it with `ν = 1`, since `E[exp(1)] = e > 2`.
-/

@[expose] public section

open Matrix MeasureTheory

namespace DomainsTest.Biology.Omics.ConfoundedGLMSample

open Domains.Biology.Omics.ConfoundedGLM

/-- One sample, one gene, one covariate and one confounder with `x = 1`, `w = 2`, `B = 1`,
`Γ = 3` and `D = 1`: the confounder is `z = D x + w = 3` and `θ* = B x + Γ z = 10`. -/
example :
    trueNaturalParam (fun _ : Unit => !![(1 : ℝ)]) (fun _ => !![2]) !![1] !![3] !![1] () =
      !![10] := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [trueNaturalParam, naturalParamMatrix, Matrix.mul_apply, Function.swap, vecHead]

/-- The same natural parameters in terms of the confounder `z = 3`. -/
example :
    trueNaturalParam (fun _ : Unit => !![(1 : ℝ)]) (fun _ => !![2]) !![1] !![3] !![1] () =
      naturalParamMatrix !![1] !![1] !![3] !![3] := by
  rw [trueNaturalParam_eq]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [naturalParamMatrix, Matrix.mul_apply, Function.swap, vecHead]

/-- The zero vector is `ν`-sub-Gaussian for every `ν > 0`. -/
example (μ : Measure ℝ) [IsProbabilityMeasure μ] {k : ℕ} {ν : ℝ} (hν : 0 < ν) :
    IsSubGaussianVector μ (fun _ => (0 : Fin k → ℝ)) ν := by
  refine ⟨hν, fun u _ => ?_⟩
  simp

/-- The constant vector `1` is not `1`-sub-Gaussian: `E[exp(1)] = e > 2`. -/
example (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ¬ IsSubGaussianVector μ (fun _ => (![1] : Fin 1 → ℝ)) 1 := by
  rintro ⟨-, h⟩
  have h1 := h ![1] (by simp)
  simp only [Fin.sum_univ_one, Matrix.cons_val_fin_one, mul_one, one_pow, div_one,
    lintegral_const, measure_univ] at h1
  have h2 : Real.exp 1 ≤ 2 := by
    have := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2)).mp
      (by simpa using h1)
    exact this
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

end DomainsTest.Biology.Omics.ConfoundedGLMSample
