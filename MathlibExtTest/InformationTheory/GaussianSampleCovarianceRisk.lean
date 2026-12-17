/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.GaussianSampleCovarianceRisk

open InformationTheory ProbabilityTheory MeasureTheory Matrix

-- A scalar standard normal has variance-estimation risk 2/n for this estimator.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → EuclideanSpace ℝ (Fin 1))
    (hi : iIndepFun X P) (hl : ∀ r, HasLaw (X r) (multivariateGaussian 0 1) P) :
    (∫ w, ((∑ r, X r w 0 * X r w 0) / (n : ℝ) - 1) ^ 2 ∂P) = 2 / (n : ℝ) := by
  have h := gaussian_sample_covariance_risk hn 1 Matrix.PosSemidef.one X hi hl
  norm_num [Matrix.trace, Matrix.diag] at h
  exact h
