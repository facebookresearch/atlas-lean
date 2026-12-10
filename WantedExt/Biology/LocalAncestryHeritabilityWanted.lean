/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.GREMLREML
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Domains.Biology.StatisticalGenetics.LocalAncestryHeritability

/-! # Heritability explained by local ancestry in a two-way admixed population -/

@[expose] public section

namespace WantedExt.Biology.LocalAncestryHeritabilityWanted

open MeasureTheory ProbabilityTheory

/-- Centered Gaussian working model for the plug-in procedure. The matrix contains local
ancestry dosages standardized using empirical ancestry means and variances; `GREML.grm`
builds its kinship matrix and `GREMLREML.gremlCov` supplies the variance-component covariance.
Global ancestry and principal components enter as fixed effects before this centered model. -/
noncomputable def ancestryMixedModel {n N : ℕ} (Γ : Matrix (Fin n) (Fin N) ℝ)
    (v : ℝ × ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0
    (MathlibExt.Biology.StatisticalGenetics.GREMLREML.gremlCov
      (MathlibExt.Biology.StatisticalGenetics.GREML.grm Γ) v)

/-- Local-ancestry variance-component ratio `σ_γ² / (σ_γ² + σ_ε²)` at `v = (σ_γ², σ_ε²)`: the
local-ancestry variance component over the total variance, interpreted for nonnegative variance
components with positive total variance. -/
noncomputable def ancestryVarianceRatio (v : ℝ × ℝ) : ℝ := v.1 / (v.1 + v.2)

/-- Plug-in SNP-heritability estimate `ĥ² = (σ_γ² / (σ_γ² + σ_ε²)) / (2 θ (1 − θ) F)` from the
variance components `v = (σ_γ², σ_ε²)`, the mean global ancestry `θ` and a value `F` of `F_STC`,
interpreted when the denominator is nonzero. It is an estimate, not an identity: it is not
claimed to equal the population SNP heritability. -/
noncomputable def pluginHeritability (θ F : ℝ) (v : ℝ × ℝ) : ℝ :=
  ancestryVarianceRatio v / (2 * θ * (1 - θ) * F)

end WantedExt.Biology.LocalAncestryHeritabilityWanted
