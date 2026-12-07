/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.StochasticImmunotherapyAeTendstoUniformlyOn
import DomainsTest.Biology.CancerGenomics.StochasticImmunotherapy

/-!
# Almost-sure convergence of total cancer abundance

The existing one-genotype, two-phenotype example has active killing, switching, mutation,
T-cell stimulation and cytokine release. Varying its birth-reducing competition coefficient
over all real values tests the absence of a sign restriction. Starting from the example's
positive abundances, the total cancer abundance converges almost surely and uniformly to
the sum of the two deterministic cancer coordinates on each fixed positive horizon.

Source: M. Baar, L. Coquille, H. Mayer, M. Hölzel, M. Rogava, T. Tüting and A. Bovier,
*A stochastic model for immunotherapy of cancer*, Scientific Reports 6 (2016), 24169,
Section 2.3, Proposition 1 (numbering of the preprint arXiv:1505.00452v3); the source derives it
from S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley
(1986), ch. 11, Theorem 2.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
open Domains.Biology.CancerGenomics.StochasticImmunotherapy
open MathlibExt.Biology.Dynamics
open DomainsTest.Biology.CancerGenomics.StochasticImmunotherapy (ex half)

namespace DomainsTest.Biology.CancerGenomics.StochasticImmunotherapyAeTendstoUniformlyOn

private noncomputable def therapy (competition : ℝ) : Params Unit Bool Unit Unit :=
  { ex with cb := fun _ _ => competition }

private theorem total_cancer_limit (competition : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {Y : Event Unit Bool Unit Unit → ℝ≥0 → Ω → ℕ}
    {X : ℕ → Ω → ℝ → Trait Unit Bool Unit Unit → ℕ}
    {x : ℝ → Trait Unit Bool Unit Unit → ℝ}
    (hY : ∀ r, IsPoissonProcess (Y r) 1 Pr)
    (hchain : ∀ K, ∀ᵐ ω ∂Pr,
      StochasticCRNLLN.IsChainPath ((therapy competition).chain K)
        (fun r u => Y r u ω) (X K ω))
    (hinit : ∀ᵐ ω ∂Pr,
      Tendsto (fun K => StochasticCRNLLN.scaled K (X K ω 0)) atTop (𝓝 half))
    (hx : (therapy competition).IsSolution x) (hx0 : x 0 = half)
    {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂Pr,
      TendstoUniformlyOn
        (fun K t => (X K ω t (.cancer () true) : ℝ) / K +
          (X K ω t (.cancer () false) : ℝ) / K)
        (fun t => x t (.cancer () true) + x t (.cancer () false)) atTop (Icc 0 T) := by
  have h := Domains.Biology.CancerGenomics.StochasticImmunotherapyAeTendstoUniformlyOn.ae_tendstoUniformlyOn
    (therapy competition) hY hchain hinit hx hx0 hT
  have heval : ∀ i : Trait Unit Bool Unit Unit,
      UniformContinuous (fun v : Trait Unit Bool Unit Unit → ℝ => v i) :=
    uniformContinuous_pi.mp uniformContinuous_id
  filter_upwards [h] with ω hω
  exact ((heval (.cancer () true)).add (heval (.cancer () false))).comp_tendstoUniformlyOn hω

end DomainsTest.Biology.CancerGenomics.StochasticImmunotherapyAeTendstoUniformlyOn
