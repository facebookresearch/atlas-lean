/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Omics.HierarchicalPoissonGammaSpikeIn
import Mathlib.Tactic.NormNum

/-!
# Tests of the hierarchical Poisson–gamma model

Specialize
`WantedExt.Biology.HierarchicalPoissonGammaSpikeInWanted.hierarchical_poisson_gamma_spike_in`
to two genes, one biological and one spike-in, and one cell. The positive parameters are
`μ = 2`, `φ = 3`, `s = 4`, `θ = 1/2` and `δ = 1/3`. The corollary checks effect moments,
biological count mean `24` and variance `600`, spike-in count mean `8` and variance `40`,
and the spike-in negative-binomial law with size `2` and mean `8`.

## Main results

* `DomainsTest.Biology.Omics.HierarchicalPoissonGammaSpikeIn.concrete_model` checks both gene
  branches and the Gamma effects at the stated parameters.

Source: C. A. Vallejos, J. C. Marioni and S. Richardson, "BASiCS: Bayesian Analysis
of Single-Cell Sequencing Data", PLoS Computational Biology 11(6) (2015), e1004333,
Materials and Methods, "The BASiCS model", Equations (1)-(5),
https://doi.org/10.1371/journal.pcbi.1004333, PMCID PMC4480965.
-/

namespace DomainsTest.Biology.Omics.HierarchicalPoissonGammaSpikeIn

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.HierarchicalPoissonGammaSpikeInWanted
open scoped NNReal ENNReal

/-- `DomainsTest.Biology.Omics.HierarchicalPoissonGammaSpikeIn.concrete_model` specializes the
model to the positive parameters above, under a probability measure, measurability of counts and
effects, independent Gamma laws and the conditional product-Poisson likelihood. -/
private theorem concrete_model
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin 2 → Fin 1 → Ω → ℕ)
    (nu : Fin 1 → Ω → ℝ) (rho : Fin 2 → Fin 1 → Ω → ℝ)
    (hX : ∀ i j, Measurable (X i j))
    (hnu : ∀ j, Measurable (nu j)) (hrho : ∀ i j, Measurable (rho i j))
    (hnuLaw : ∀ j, HasLaw (nu j) (gammaMeasure 2 (1 / 2)) P)
    (hrhoLaw : ∀ i j, HasLaw (rho i j) (gammaMeasure 3 3) P)
    (hIndep : iIndepFun (Sum.elim nu (fun p : Fin 2 × Fin 1 => rho p.1 p.2)) P)
    (hlikelihood : condDistrib (fun ω (p : Fin 2 × Fin 1) => X p.1 p.2 ω)
      (fun ω => (fun j => nu j ω, fun i j => rho i j ω)) P
      =ᵐ[P.map (fun ω => (fun j => nu j ω, fun i j => rho i j ω))]
      fun p => Measure.pi (fun q : Fin 2 × Fin 1 =>
        poissonMeasure (poissonRate 1 (fun _ => 2) (fun _ => 3)
          q.1 q.2 (p.1 q.2) (p.2 q.1 q.2)))) :
    (Integrable (nu 0) P ∧ (∫ ω, nu 0 ω ∂P) = 4) ∧
    variance (nu 0) P = 8 ∧
    (∀ i : Fin 2, Integrable (rho i 0) P ∧ (∫ ω, rho i 0 ω ∂P) = 1) ∧
    (∀ i : Fin 2, variance (rho i 0) P = 1 / 3) ∧
    (Integrable (fun ω => (X 0 0 ω : ℝ)) P ∧ (∫ ω, (X 0 0 ω : ℝ) ∂P) = 24) ∧
    variance (fun ω => (X 0 0 ω : ℝ)) P = 600 ∧
    (Integrable (fun ω => (X 1 0 ω : ℝ)) P ∧ (∫ ω, (X 1 0 ω : ℝ) ∂P) = 8) ∧
    variance (fun ω => (X 1 0 ω : ℝ)) P = 40 ∧
    HasLaw (X 1 0) (negBinomialMeasure 2 8) P := by
  have h := hierarchical_poisson_gamma_spike_in P 1 2 1 (by norm_num) (by norm_num)
    (by norm_num) (fun _ => 2) (fun _ => by norm_num) (fun _ => 3)
    (fun _ => by norm_num) (fun _ => 4) (fun _ => by norm_num) (1 / 2) (by norm_num)
    (fun _ => 1 / 3) (fun _ => by norm_num) X nu rho hX hnu hrho
    (by intro j; convert hnuLaw j using 1; norm_num)
    (by intro i j; convert hrhoLaw i j using 1; norm_num) hIndep hlikelihood
  refine ⟨?_, ?_, (fun i => h.2.2.1 i 0), (fun i => h.2.2.2.1 i 0), ?_, ?_, ?_, ?_, ?_⟩
  · exact h.1 0
  · convert h.2.1 0 using 1; norm_num
  · convert h.2.2.2.2.1 0 0 using 1; norm_num [marginalMean]
  · convert h.2.2.2.2.2.1 0 0 using 1;
      norm_num [marginalVariance, marginalMean, biologicalIndicator]
  · convert h.2.2.2.2.1 1 0 using 1; norm_num [marginalMean]
  · convert h.2.2.2.2.2.1 1 0 using 1;
      norm_num [marginalVariance, marginalMean, biologicalIndicator]
  · convert h.2.2.2.2.2.2 1 0 (by norm_num) using 1; norm_num

end DomainsTest.Biology.Omics.HierarchicalPoissonGammaSpikeIn
