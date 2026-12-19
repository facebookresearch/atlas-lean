/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.MultivariateLaplace

/-!
# Multivariate Laplace prior tests

Tests for `multivariateLaplace_normalScaleMixture` on concrete instances: a two-trait
diagonal scale matrix with distinct eigenvalues, and the one-trait double-exponential
density and variance.

## References

D. Gianola and R. L. Fernando, "A multiple-trait Bayesian Lasso for genome-enabled analysis
and prediction of complex traits", Genetics 214 (2020), section "Multivariate Laplace prior
distribution for marker effects", Equations (7)–(13),
https://doi.org/10.1534/genetics.119.302934 (PMC7017027).
-/

open MeasureTheory ProbabilityTheory

namespace DomainsTest.Biology.StatisticalGenetics.MultivariateLaplace

/-- A non-degenerate two-trait scale matrix with distinct eigenvalues. -/
private noncomputable def testS : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun i => (i.val : ℝ) + 2)

private theorem testS_pos : testS.PosDef :=
  Matrix.PosDef.diagonal (fun i => by positivity)

private theorem testS00 : testS 0 0 = 2 := by
  simp [testS]

private theorem testS01 : testS 0 1 = 0 := by
  simp [testS]

-- The mixture is the stated density on a concrete two-trait instance.
example : multivariateLaplacePrior 2 testS = volume.withDensity
    (fun β => ENNReal.ofReal (multivariateLaplacePDFReal 2 testS β)) :=
  (multivariateLaplace_normalScaleMixture 2 (by norm_num) testS testS_pos).1

-- The mean is zero on a concrete two-trait instance.
example : (∫ β, β ∂multivariateLaplacePrior 2 testS) = 0 :=
  (multivariateLaplace_normalScaleMixture 2 (by norm_num) testS testS_pos).2.1

-- The covariance formula on the diagonal: `4 * (2 + 1) * 2 = 24`.
example : covariance (fun β => β 0) (fun β => β 0)
    (multivariateLaplacePrior 2 testS) = 24 := by
  have h := (multivariateLaplace_normalScaleMixture 2 (by norm_num) testS
    testS_pos).2.2.1 0 0
  rw [testS00] at h
  norm_num at h
  exact h

-- The covariance formula off the diagonal: `4 * (2 + 1) * 0 = 0`.
example : covariance (fun β => β 0) (fun β => β 1)
    (multivariateLaplacePrior 2 testS) = 0 := by
  have h := (multivariateLaplace_normalScaleMixture 2 (by norm_num) testS
    testS_pos).2.2.1 0 1
  rw [testS01] at h
  norm_num at h
  exact h

-- The variance corollary on a concrete two-trait instance.
example : variance (fun β => β 0) (multivariateLaplacePrior 2 testS) = 24 := by
  rw [← covariance_self (by fun_prop)]
  have h := (multivariateLaplace_normalScaleMixture 2 (by norm_num) testS
    testS_pos).2.2.1 0 0
  rw [testS00] at h
  norm_num at h
  exact h

/-- A one-trait scale matrix. -/
private noncomputable def testS1 : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.diagonal (fun _ => (5 : ℝ))

private theorem testS1_pos : testS1.PosDef :=
  Matrix.PosDef.diagonal (fun _ => by norm_num)

private theorem testS100 : testS1 0 0 = 5 := by
  simp [testS1]

/-- A nonzero one-trait effect vector. -/
private noncomputable def testβ : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ => (1 : ℝ))

private theorem testβ0 : testβ 0 = 1 := rfl

-- The one-dimensional density is the double-exponential law at a nonzero effect.
example : multivariateLaplacePDFReal 1 testS1 testβ =
    (1 / (2 * Real.sqrt 20)) * Real.exp (-1 / Real.sqrt 20) := by
  have h := (multivariateLaplace_normalScaleMixture 2 (by norm_num) testS
    testS_pos).2.2.2.1 testS1 testS1_pos testβ
  rw [testS100, testβ0] at h
  norm_num at h ⊢
  exact h

-- The one-dimensional variance is `8 * 5 = 40`.
example : variance (fun β => β 0) (multivariateLaplacePrior 1 testS1) = 40 := by
  have h := (multivariateLaplace_normalScaleMixture 2 (by norm_num) testS
    testS_pos).2.2.2.2 testS1 testS1_pos
  rw [testS100] at h
  norm_num at h
  exact h

end DomainsTest.Biology.StatisticalGenetics.MultivariateLaplace
