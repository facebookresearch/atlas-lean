/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.StochasticImmunotherapy
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Almost-sure large-population limit of the immunotherapy model

Proposition 1 of Baar, Coquille, Mayer, Hölzel, Rogava, Tüting and Bovier states that, for a
joint realization of the individual-based immunotherapy model at all scales `K`, the rescaled
abundances converge almost surely, uniformly on every interval `[0, T]`, to the solution of the
quadratic system of the large-population limit. The model, the system, uniqueness of its solutions,
global existence of nonnegative solutions when the birth-reducing competition kernel and the initial
abundances are nonnegative, and the same limit in probability are proved in
`Domains.Biology.CancerGenomics.StochasticImmunotherapy`. The joint realization is Kurtz's random
time-change representation driven by one family of unit-rate Poisson processes shared by all
scales `K`.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.StochasticImmunotherapyWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
open Domains.Biology.CancerGenomics.StochasticImmunotherapy
open MathlibExt.Biology.Dynamics

/-- **Almost-sure large-population limit of the immunotherapy model.** Let `M` be the parameters
of the model on finite genotype, phenotype, T-cell and cytokine types and `Pr` a probability
measure. For every event `r` let `Y r` be a Poisson process of rate `1` under `Pr`, the same for
every scale `K`, and for every scale `K` let almost every sample path `X K ω` of the counts solve
the random time-change equations of the model at scale `K` driven by the paths of the `Y r`
(`StochasticCRNLLN.IsChainPath (M.chain K)`). Suppose that almost surely the rescaled initial
counts `X K ω 0 / K` converge to `v₀` as `K → ∞`, and let `x` be a solution of the system of
Proposition 1 (`Params.IsSolution`) with `x 0 = v₀`. Then for every `T > 0`, almost surely the
rescaled counts `X K ω t / K` converge to `x t` uniformly in `t ∈ [0, T]` as `K → ∞`.

Source: M. Baar, L. Coquille, H. Mayer, M. Hölzel, M. Rogava, T. Tüting and A. Bovier,
*A stochastic model for immunotherapy of cancer*, Scientific Reports 6 (2016), 24169,
Section 2.3, Proposition 1 (numbering of the preprint arXiv:1505.00452v3); the source derives it
from S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley
(1986), ch. 11, Theorem 2.1. -/
public theorem_wanted ae_tendstoUniformlyOn {G P Z W : Type*} [Fintype G] [Fintype P]
    [Fintype Z] [Fintype W] [DecidableEq G] [DecidableEq P] [DecidableEq Z] [DecidableEq W]
    (M : Params G P Z W) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {Y : Event G P Z W → ℝ≥0 → Ω → ℕ}
    {X : ℕ → Ω → ℝ → Trait G P Z W → ℕ} {v₀ : Trait G P Z W → ℝ} {x : ℝ → Trait G P Z W → ℝ}
    (hY : ∀ r, IsPoissonProcess (Y r) 1 Pr)
    (hchain : ∀ K, ∀ᵐ ω ∂Pr,
      StochasticCRNLLN.IsChainPath (M.chain K) (fun r u => Y r u ω) (X K ω))
    (hinit : ∀ᵐ ω ∂Pr, Tendsto (fun K => StochasticCRNLLN.scaled K (X K ω 0)) atTop (𝓝 v₀))
    (hx : M.IsSolution x) (hx0 : x 0 = v₀) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂Pr,
      TendstoUniformlyOn (fun K t => StochasticCRNLLN.scaled K (X K ω t)) x atTop (Icc 0 T)

end WantedExt.Biology.CancerGenomics.StochasticImmunotherapyWanted
