/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.SubstitutionModels
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Domains.Biology.GLMPhylogeographicDiffusion

@[expose] public section

namespace WantedExt.Biology.GLMPhylogeographicDiffusionWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Phylogenetics.SubstitutionModels
open scoped BigOperators

/-- The relative GLM generator is a rate matrix for all coefficients and inclusions. -/
theorem isRateMatrix_glmRelativeRate {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (β : κ → ℝ) (δ : κ → Bool) (x : ι → ι → κ → ℝ) :
    IsRateMatrix (glmRelativeRate β δ x) := by
  apply isRateMatrix_gtrRate
  · intro i
    exact zero_le_one
  · intro i j hij
    exact (Real.exp_pos _).le

end WantedExt.Biology.GLMPhylogeographicDiffusionWanted
