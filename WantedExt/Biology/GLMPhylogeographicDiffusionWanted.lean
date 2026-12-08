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

@[expose] public section

namespace WantedExt.Biology.GLMPhylogeographicDiffusionWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Phylogenetics.SubstitutionModels
open scoped BigOperators

/-- The relative GLM generator: exponential linear predictors off the diagonal and
minus their row sum on the diagonal. `true` represents inclusion and `false` exclusion.
The constant frequencies in `gtrRate` are an algebraic construction; predictors are
indexed by ordered pairs and need not be symmetric. -/
noncomputable def glmRelativeRate {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (β : κ → ℝ) (δ : κ → Bool) (x : ι → ι → κ → ℝ) : Matrix ι ι ℝ :=
  gtrRate (fun _ => 1) (fun i j =>
    Real.exp (∑ p, (if δ p then (1 : ℝ) else 0) * β p * x i j p))

/-- The relative GLM generator is a rate matrix for all coefficients and inclusions. -/
theorem isRateMatrix_glmRelativeRate {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (β : κ → ℝ) (δ : κ → Bool) (x : ι → ι → κ → ℝ) :
    IsRateMatrix (glmRelativeRate β δ x) := by
  apply isRateMatrix_gtrRate
  · intro i
    exact zero_le_one
  · intro i j hij
    exact (Real.exp_pos _).le

/-- Increase just the predictor `p` for the ordered pair `(i, j)` by one. -/
def unitIncrease {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (x : ι → ι → κ → ℝ) (i j : ι) (p : κ) : ι → ι → κ → ℝ :=
  fun a b k => if a = i ∧ b = j ∧ k = p then x a b k + 1 else x a b k

/-- Inclusion Bayes factor, as the likelihood ratio of the observed event `D`
under the prior conditioned on inclusion and exclusion. -/
noncomputable def inclusionBayesFactor {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (δ : Ω → Bool) (D : Set Ω) : ℝ :=
  (cond P {ω | δ ω = true}).real D / (cond P {ω | δ ω = false}).real D

/-- GLM parameterization of discrete phylogeographic diffusion on finite locations
with finitely many real predictors. For every coefficient vector and binary inclusion
vector, `Q = μ • glmRelativeRate β δ x`, with `μ > 0`, has strictly positive jump rates
and zero row sums. Increasing one included predictor by one multiplies its jump rate
by `exp (β p)`.

The random inclusion indicators have independent Bernoulli laws with parameter `q`.
For observed data represented by a measurable event `D` of positive probability, the
inclusion likelihood ratio equals posterior inclusion odds divided by `q / (1 - q)`.
Measurability is the standard random-variable condition. The additional conditions
`0 < q < 1` and positive posterior exclusion probability specify the domain of finite
odds; zero posterior inclusion probability is allowed. This event formulation covers
positive-probability observations; it does not define conditioning on null events.

Sources: M. A. Suchard et al., "Bayesian phylogenetic and phylodynamic data integration
using BEAST 1.10", Virus Evolution 4 (2018), vey016, Section 2 (discrete trait models),
https://doi.org/10.1093/ve/vey016; P. Lemey et al., "Unifying viral genetics and human
transportation data to predict the global transmission dynamics of human influenza
H3N2", PLoS Pathogens 10 (2014), e1003932, https://doi.org/10.1371/journal.ppat.1003932. -/
theorem_wanted glm_parameterization_properties {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (μ : ℝ) (hμ : 0 < μ) (β : κ → ℝ) (x : ι → ι → κ → ℝ) :
    (∀ δ : κ → Bool,
      IsRateMatrix (μ • glmRelativeRate β δ x) ∧
      (∀ i j, i ≠ j → 0 < (μ • glmRelativeRate β δ x) i j) ∧
      (∀ i, ∑ j, (μ • glmRelativeRate β δ x) i j = 0)) ∧
    (∀ (δ : κ → Bool) (i j : ι) (p : κ), i ≠ j → δ p = true →
      (μ • glmRelativeRate β δ (unitIncrease x i j p)) i j =
        Real.exp (β p) * (μ • glmRelativeRate β δ x) i j) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (δ : κ → Ω → Bool) (q : unitInterval) (D : Set Ω)
      (hδ : ∀ p, Measurable (δ p)) (hindep : iIndepFun δ P)
      (hlaw : ∀ p, HasLaw (δ p) (bernoulliMeasure true false q) P)
      (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1)
      (hD : MeasurableSet D) (hDpos : P D ≠ 0),
      ∀ p, 0 < (cond P D).real {ω | δ p ω = false} →
        inclusionBayesFactor P (δ p) D =
          ((cond P D).real {ω | δ p ω = true} /
            (cond P D).real {ω | δ p ω = false}) / ((q : ℝ) / (1 - (q : ℝ))))

end WantedExt.Biology.GLMPhylogeographicDiffusionWanted
