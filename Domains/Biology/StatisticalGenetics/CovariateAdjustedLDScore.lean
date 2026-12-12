/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Domains.Biology.StatisticalGenetics.LDScore

/-!
# Covariate-adjusted in-sample LD scores

LD scores of genotypes residualized on covariates and restandardized on a selected sample of
individuals, as in covariate-adjusted LD-score regression.
-/

@[expose] public section

namespace WantedExt.Biology.CovariateAdjustedLDScoreWanted

open MathlibExt.Biology.StatisticalGenetics.LDScore
open scoped Matrix

noncomputable def residualGenotypes {N M K : ℕ}
    (X : Matrix (Fin N) (Fin M) ℝ) (C : Matrix (Fin N) (Fin K) ℝ) :
    Matrix (Fin N) (Fin M) ℝ :=
  (1 - C * (Cᵀ * C)⁻¹ * Cᵀ) * X

noncomputable def sampledStandardizedGenotypes {N M S : ℕ}
    (A : Matrix (Fin N) (Fin M) ℝ) (sample : Fin S → Fin N) :
    Matrix (Fin S) (Fin M) ℝ :=
  let centered : Matrix (Fin S) (Fin M) ℝ :=
    fun i j => A (sample i) j - (∑ t, A (sample t) j) / S
  fun i j => centered i j / Real.sqrt ((∑ t, centered t j ^ 2) / S)

attribute [nolint docBlame] residualGenotypes sampledStandardizedGenotypes

/-- **Covariate-adjusted in-sample LD scores** are the vector `ℓ̃` defined by
`ℓ̃(j) = ldScore Z j = ∑ k, ldCorr Z j k ^ 2`. Here `X` has standardized columns,
`C` has column-centred covariates and nonsingular Gram matrix `Cᵀ C`, and
`A = (I - C (Cᵀ C)⁻¹ Cᵀ) X`. For an injective selection `sample : Fin S → Fin N`,
put `a(i,j) = A(sample i,j) - (∑ t, A(sample t,j)) / S` and
`Z(i,j) = a(i,j) / √((∑ t, a(t,j)^2) / S)`. Thus `ldCorr Z j k` is the
sample correlation of the selected residualized columns when both have positive
variance. A zero-variance column is assigned zero correlations by the convention
`x / 0 = 0`. The full cohort is the instance `S = N`, `sample = id`; a realized
subsample uses the same definition. The numbers of individuals, markers and selected
individuals are positive. Nonsingularity makes the displayed ordinary inverse valid.

Source: Y. Luo et al., "Estimating heritability and its enrichment in tissue-specific
gene sets in admixed populations", Human Molecular Genetics 30(16) (2021), Materials
and Methods, "Mathematical framework of cov-LDSC", Equations 1–2,
https://doi.org/10.1093/hmg/ddab130. -/
@[nolint unusedArguments]
public noncomputable def covariateAdjustedInSampleLDScore {N M K S : ℕ}
    (X : Matrix (Fin N) (Fin M) ℝ) (C : Matrix (Fin N) (Fin K) ℝ)
    (sample : Fin S → Fin N) (hN : 0 < N) (hM : 0 < M) (hS : 0 < S)
    (hX : IsStandardized X) (hC : ∀ k, ∑ i, C i k = 0)
    (hGram : (Cᵀ * C).det ≠ 0) (hSample : Function.Injective sample) :
    {ℓ : Fin M → ℝ // ∀ j,
      ℓ j = ldScore (sampledStandardizedGenotypes (residualGenotypes X C) sample) j} :=
  ⟨fun j => ldScore (sampledStandardizedGenotypes (residualGenotypes X C) sample) j,
    fun _ => rfl⟩

end WantedExt.Biology.CovariateAdjustedLDScoreWanted
