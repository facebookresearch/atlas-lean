/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.BayesianGReX
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Bayesian GReX with cis- and trans-eQTL priors

A two-sample, two-SNP instance with one cis and one trans SNP: centered genotypes and
expression, positive noise variance and hyperprior parameters, and the cis/trans partition
are verified computationally. Assuming the model's Beta, inverse-gamma, latent-prior and
integrability hypotheses, the posterior inclusion-probability bounds, the per-SNP
posterior-mean factorization, the sampling-law density at concrete weights, and the GReX
posterior-mean identification with exact weights are derived from `grex_eq_posteriorMean`
on this instance. In addition, `grex` is evaluated on concrete weights, and
`posteriorInclusionProbability` and `posteriorSlabMean` are evaluated on explicit Dirac
measures, including a two-point instance with nontrivial inclusion events, giving concrete
posterior inclusion probabilities, slab means and GReX values.

Source (the model and the GReX sum: Material and Methods, Equations 1–5; the posterior-mean
identification above is not stated there): J. M. Luningham, J. Chen, S. Tang, et al.,
"Bayesian Genome-wide TWAS Method to Leverage both cis- and trans-eQTL Information through
Summary Statistics", American Journal of Human Genetics 107 (2020), 714–726,
https://doi.org/10.1016/j.ajhg.2020.08.022.
-/

namespace DomainsTest.Biology.StatisticalGenetics.BayesianGReX

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.BayesianGReXWanted
open scoped ENNReal NNReal

private def X : Fin 2 → Fin 2 → ℝ := ![![1, -1], ![-1, 1]]

private def E : Fin 2 → ℝ := ![1, -1]

private def Xtest : Fin 1 → Fin 2 → ℝ := ![![2, 3]]

private def isCis : Fin 2 → Bool := ![true, false]

private def chromosome : Fin 2 → ℕ := ![7, 12]

private def geneChromosome : ℕ := 7

private def distanceToGene : Fin 2 → ℕ := ![100, 200]

private def noiseVar : ℝ≥0 := 1

private def constOne : Bool → ℝ := fun _ => 1

private theorem hPartition : ∀ i, isCis i = true ↔
    chromosome i = geneChromosome ∧ distanceToGene i ≤ 1000000 := by
  decide

private theorem hCenteredX : ∀ i, ∑ j, X j i = 0 := by
  intro i
  fin_cases i <;> norm_num [X, Fin.sum_univ_two]

private theorem hCenteredE : ∑ j, E j = 0 := by
  norm_num [E, Fin.sum_univ_two]

private theorem hNoise : 0 < noiseVar := by
  norm_num [noiseVar]

private theorem hHyper : ∀ c, 0 < constOne c ∧ 0 < constOne c ∧ 0 < constOne c ∧
    0 < constOne c :=
  fun _ => ⟨one_pos, one_pos, one_pos, one_pos⟩

private theorem twoSNP_model {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (H : Ω → Hyperparameters) (γ : Ω → Fin 2 → Bool)
    (β : Ω → Fin 2 → ℝ) (hH : Measurable H) (hγ : Measurable γ) (hβ : Measurable β)
    (hBeta : ∀ c, P.map (fun ω => (H ω).1 c : Ω → ℝ) =
      betaMeasure (constOne c) (constOne c))
    (hIG : ∀ c, P.map (fun ω => (H ω).2 c : Ω → ℝ) =
      invGammaMeasure (constOne c) (constOne c))
    (hLatent : ∀ᵐ θ ∂P.map H,
      condDistrib (fun ω => (γ ω, β ω)) H P θ = latentPrior isCis noiseVar θ)
    (hMean : ∀ i, Integrable (fun ω => β ω i)
      ((posterior P X E noiseVar γ β).restrict {ω | γ ω i = true}))
    (PPHat : Fin 2 → unitInterval) (wHat : Fin 2 → ℝ) :
    (∀ᵐ θ ∂P.map H,
      condDistrib (fun ω => effects (γ ω) (β ω)) H P θ =
        Measure.pi (fun i => spikeSlab θ (isCis i) noiseVar)) ∧
    (∀ w : Fin 2 → ℝ, samplingLaw X w noiseVar =
      (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)).withDensity
        (fun y => ∏ j, gaussianPDF (linearPredictor X w j) noiseVar (y j))) ∧
    IsProbabilityMeasure (posterior P X E noiseVar γ β) ∧
    (∀ i, 0 ≤ posteriorInclusionProbability (posterior P X E noiseVar γ β) γ i ∧
      posteriorInclusionProbability (posterior P X E noiseVar γ β) γ i ≤ 1 ∧
      (∫ ω, effects (γ ω) (β ω) i ∂posterior P X E noiseVar γ β) =
        posteriorInclusionProbability (posterior P X E noiseVar γ β) γ i *
          posteriorSlabMean (posterior P X E noiseVar γ β) γ β i) ∧
    ((∀ i, (PPHat i : ℝ) =
        posteriorInclusionProbability (posterior P X E noiseVar γ β) γ i ∧
      wHat i = posteriorSlabMean (posterior P X E noiseVar γ β) γ β i) →
      ∀ j, grex Xtest PPHat wHat j =
        ∫ ω, linearPredictor Xtest (effects (γ ω) (β ω)) j
          ∂posterior P X E noiseVar γ β) :=
  grex_eq_posteriorMean P 2 2 1 X E Xtest isCis chromosome geneChromosome distanceToGene
    hPartition hCenteredX hCenteredE noiseVar hNoise constOne constOne constOne constOne
    hHyper H γ β hH hγ hβ hBeta hIG hLatent hMean PPHat wHat

private theorem pip_bounds_cis_trans {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (H : Ω → Hyperparameters) (γ : Ω → Fin 2 → Bool)
    (β : Ω → Fin 2 → ℝ) (hH : Measurable H) (hγ : Measurable γ) (hβ : Measurable β)
    (hBeta : ∀ c, P.map (fun ω => (H ω).1 c : Ω → ℝ) =
      betaMeasure (constOne c) (constOne c))
    (hIG : ∀ c, P.map (fun ω => (H ω).2 c : Ω → ℝ) =
      invGammaMeasure (constOne c) (constOne c))
    (hLatent : ∀ᵐ θ ∂P.map H,
      condDistrib (fun ω => (γ ω, β ω)) H P θ = latentPrior isCis noiseVar θ)
    (hMean : ∀ i, Integrable (fun ω => β ω i)
      ((posterior P X E noiseVar γ β).restrict {ω | γ ω i = true})) :
    0 ≤ posteriorInclusionProbability (posterior P X E noiseVar γ β) γ 0 ∧
      posteriorInclusionProbability (posterior P X E noiseVar γ β) γ 0 ≤ 1 ∧
      0 ≤ posteriorInclusionProbability (posterior P X E noiseVar γ β) γ 1 ∧
      posteriorInclusionProbability (posterior P X E noiseVar γ β) γ 1 ≤ 1 := by
  have h := (twoSNP_model P H γ β hH hγ hβ hBeta hIG hLatent hMean
    (fun _ => 0) (fun _ => 0)).2.2.2.1
  exact ⟨(h 0).1, (h 0).2.1, (h 1).1, (h 1).2.1⟩

private theorem effect_factor_cis_trans {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (H : Ω → Hyperparameters) (γ : Ω → Fin 2 → Bool)
    (β : Ω → Fin 2 → ℝ) (hH : Measurable H) (hγ : Measurable γ) (hβ : Measurable β)
    (hBeta : ∀ c, P.map (fun ω => (H ω).1 c : Ω → ℝ) =
      betaMeasure (constOne c) (constOne c))
    (hIG : ∀ c, P.map (fun ω => (H ω).2 c : Ω → ℝ) =
      invGammaMeasure (constOne c) (constOne c))
    (hLatent : ∀ᵐ θ ∂P.map H,
      condDistrib (fun ω => (γ ω, β ω)) H P θ = latentPrior isCis noiseVar θ)
    (hMean : ∀ i, Integrable (fun ω => β ω i)
      ((posterior P X E noiseVar γ β).restrict {ω | γ ω i = true})) :
    (∫ ω, effects (γ ω) (β ω) 0 ∂posterior P X E noiseVar γ β) =
        posteriorInclusionProbability (posterior P X E noiseVar γ β) γ 0 *
          posteriorSlabMean (posterior P X E noiseVar γ β) γ β 0 ∧
      (∫ ω, effects (γ ω) (β ω) 1 ∂posterior P X E noiseVar γ β) =
        posteriorInclusionProbability (posterior P X E noiseVar γ β) γ 1 *
          posteriorSlabMean (posterior P X E noiseVar γ β) γ β 1 := by
  have h := (twoSNP_model P H γ β hH hγ hβ hBeta hIG hLatent hMean
    (fun _ => 0) (fun _ => 0)).2.2.2.1
  exact ⟨(h 0).2.2, (h 1).2.2⟩

private theorem samplingLaw_one_two {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (H : Ω → Hyperparameters) (γ : Ω → Fin 2 → Bool)
    (β : Ω → Fin 2 → ℝ) (hH : Measurable H) (hγ : Measurable γ) (hβ : Measurable β)
    (hBeta : ∀ c, P.map (fun ω => (H ω).1 c : Ω → ℝ) =
      betaMeasure (constOne c) (constOne c))
    (hIG : ∀ c, P.map (fun ω => (H ω).2 c : Ω → ℝ) =
      invGammaMeasure (constOne c) (constOne c))
    (hLatent : ∀ᵐ θ ∂P.map H,
      condDistrib (fun ω => (γ ω, β ω)) H P θ = latentPrior isCis noiseVar θ)
    (hMean : ∀ i, Integrable (fun ω => β ω i)
      ((posterior P X E noiseVar γ β).restrict {ω | γ ω i = true})) :
    samplingLaw X ![1, 2] noiseVar =
      (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)).withDensity
        (fun y => ∏ j, gaussianPDF (linearPredictor X ![1, 2] j) noiseVar (y j)) :=
  (twoSNP_model P H γ β hH hγ hβ hBeta hIG hLatent hMean
    (fun _ => 0) (fun _ => 0)).2.1 ![1, 2]

private theorem grex_twoSNP_expanded {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (H : Ω → Hyperparameters) (γ : Ω → Fin 2 → Bool)
    (β : Ω → Fin 2 → ℝ) (hH : Measurable H) (hγ : Measurable γ) (hβ : Measurable β)
    (hBeta : ∀ c, P.map (fun ω => (H ω).1 c : Ω → ℝ) =
      betaMeasure (constOne c) (constOne c))
    (hIG : ∀ c, P.map (fun ω => (H ω).2 c : Ω → ℝ) =
      invGammaMeasure (constOne c) (constOne c))
    (hLatent : ∀ᵐ θ ∂P.map H,
      condDistrib (fun ω => (γ ω, β ω)) H P θ = latentPrior isCis noiseVar θ)
    (hMean : ∀ i, Integrable (fun ω => β ω i)
      ((posterior P X E noiseVar γ β).restrict {ω | γ ω i = true})) :
    2 * posteriorInclusionProbability (posterior P X E noiseVar γ β) γ 0 *
        posteriorSlabMean (posterior P X E noiseVar γ β) γ β 0 +
      3 * posteriorInclusionProbability (posterior P X E noiseVar γ β) γ 1 *
        posteriorSlabMean (posterior P X E noiseVar γ β) γ β 1 =
      ∫ ω, linearPredictor Xtest (effects (γ ω) (β ω)) 0
        ∂posterior P X E noiseVar γ β := by
  have h4 := (twoSNP_model P H γ β hH hγ hβ hBeta hIG hLatent hMean
    (fun _ => 0) (fun _ => 0)).2.2.2.1
  set PPHat : Fin 2 → unitInterval := fun i =>
    ⟨posteriorInclusionProbability (posterior P X E noiseVar γ β) γ i,
      (h4 i).1, (h4 i).2.1⟩ with hPPHat
  set wHat : Fin 2 → ℝ :=
    fun i => posteriorSlabMean (posterior P X E noiseVar γ β) γ β i with hwHat
  have hExact : ∀ i, (PPHat i : ℝ) =
      posteriorInclusionProbability (posterior P X E noiseVar γ β) γ i ∧
      wHat i = posteriorSlabMean (posterior P X E noiseVar γ β) γ β i :=
    fun i => ⟨rfl, rfl⟩
  have h5 := (twoSNP_model P H γ β hH hγ hβ hBeta hIG hLatent hMean
    PPHat wHat).2.2.2.2 hExact 0
  simpa [grex, Xtest, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    hPPHat, hwHat] using h5

private theorem grex_concrete : grex Xtest ![1, 0] ![4, 5] 0 = 8 := by
  norm_num [grex, Xtest, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

private def gammaUnit : Unit → Fin 2 → Bool := fun _ => ![true, false]

private def betaUnit : Unit → Fin 2 → ℝ := fun _ => ![4, 5]

private theorem pip_dirac_unit_cis :
    posteriorInclusionProbability (Measure.dirac ()) gammaUnit 0 = 1 := by
  simp [posteriorInclusionProbability, inclusion, gammaUnit, Matrix.cons_val_zero]

private theorem pip_dirac_unit_trans :
    posteriorInclusionProbability (Measure.dirac ()) gammaUnit 1 = 0 := by
  simp [posteriorInclusionProbability, inclusion, gammaUnit, Matrix.cons_val_one]

private theorem slab_dirac_unit_cis :
    posteriorSlabMean (Measure.dirac ()) gammaUnit betaUnit 0 = 4 := by
  simp [posteriorSlabMean, betaUnit, gammaUnit, Matrix.cons_val_zero]

private theorem slab_dirac_unit_trans :
    posteriorSlabMean (Measure.dirac ()) gammaUnit betaUnit 1 = 0 := by
  simp [posteriorSlabMean, betaUnit, gammaUnit, Matrix.cons_val_one]

private def gammaTwo : Fin 2 → Fin 2 → Bool :=
  fun ω => ![decide (ω = 0), decide (ω = 1)]

private theorem pip_dirac_two_cis :
    posteriorInclusionProbability (Measure.dirac 0) gammaTwo 0 = 1 := by
  simp [posteriorInclusionProbability, inclusion, gammaTwo, Matrix.cons_val_zero]

private theorem pip_dirac_two_trans :
    posteriorInclusionProbability (Measure.dirac 0) gammaTwo 1 = 0 := by
  simp [posteriorInclusionProbability, inclusion, gammaTwo, Matrix.cons_val_one]

end DomainsTest.Biology.StatisticalGenetics.BayesianGReX
