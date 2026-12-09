/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.PartiallySampledTransmissionTreeLikelihoodWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

open MeasureTheory Filter Topology
open MathlibExt.Biology.Epidemiology.Superspreading
open WantedExt.Biology.PartiallySampledTransmissionTreeLikelihood

namespace WantedExt.Biology.OngoingTransmissionTreeLikelihood

/-- Probability of sampling a case infected at `t` by the observation cutoff. -/
noncomputable def samplingBefore (π : ℝ) (σ : ℝ → ℝ) (Tobs t : ℝ) : ℝ :=
  π * ∫ τ in Set.Icc 0 (Tobs - t), σ τ

/-- Restrict a delay density to the observation window, without normalization. -/
noncomputable def restrictedDelay (f : ℝ → ℝ) (Tobs t τ : ℝ) : ℝ :=
  if τ ∈ Set.Icc 0 (Tobs - t) then f τ else 0

/-- Sampling delay conditional on sampling by the cutoff; zero cutoff mass gives zero. -/
noncomputable def samplingDelayBefore (σ : ℝ → ℝ) (Tobs t τ : ℝ) : ℝ :=
  restrictedDelay σ Tobs t τ / (∫ s in Set.Icc 0 (Tobs - t), σ s)

/-- Average exclusion over the original generation density, including post-cutoff births. -/
noncomputable def generationAverage (γ ω : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Set.Ici 0, γ τ * ω (t + τ)

/-- Finite-generation exclusion at infection time `t`: `1` for `n = 0`; for `n + 1` it is `1`
when `Tobs ≤ t` and otherwise `(1 - samplingBefore π σ Tobs t) * ∑' k, nbPmf R r k *
generationAverage γ (exclusionApprox R r π γ σ Tobs n) t ^ k`. It encodes no sample by the
cutoff `Tobs` in the first `n` generations: at depth `n`, cases and their descendants are
unexamined, rather than required to have no offspring. -/
noncomputable def exclusionApprox (R r π : ℝ) (γ σ : ℝ → ℝ) (Tobs : ℝ) :
    ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, t =>
      if Tobs ≤ t then 1 else
        (1 - samplingBefore π σ Tobs t) *
          ∑' k : ℕ, nbPmf R r k *
            generationAverage γ (exclusionApprox R r π γ σ Tobs n) t ^ k

/-- No sample by the cutoff anywhere in the descendant tree, allowing infinite branches. -/
noncomputable def ongoingExclusionProbability (R r π : ℝ) (γ σ : ℝ → ℝ)
    (Tobs t : ℝ) : ℝ :=
  sInf (Set.range (fun n => exclusionApprox R r π γ σ Tobs n t))

/-- Infection and sampling times of the included tree are at or before the cutoff. -/
def ObservedBy (Tobs : ℝ) (T : IncludedTree) : Prop :=
  (∀ u : Node T.shape, T.infectionTime u ≤ Tobs) ∧
    (∀ u : Node T.shape, ∀ s, T.samplingTime u = some s → s ≤ Tobs)

noncomputable def observedTimingFactor (π : ℝ) (γ σ : ℝ → ℝ) (Tobs : ℝ)
    (T : IncludedTree) : ℝ :=
  ∏ u : Node T.shape,
    samplingFactor (samplingBefore π σ Tobs (T.infectionTime u))
      (samplingDelayBefore σ Tobs (T.infectionTime u))
      (T.infectionTime u) (T.samplingTime u) *
        ∏ v ∈ children T.shape u,
          restrictedDelay γ Tobs (T.infectionTime u)
            (T.infectionTime v - T.infectionTime u)

/-- Latent cases outside the observed embedding. -/
abbrev HiddenNode (T L : PlaneTree) (f : Node T → Node L) :=
  {v : Node L // v ∉ Set.range f}

/-- Fix observed infection times and assign one integration coordinate to each hidden case. -/
noncomputable def completionInfectionTime (T : IncludedTree) (L : PlaneTree)
    (f : Node T.shape → Node L) (x : HiddenNode T.shape L f → ℝ)
    (v : Node L) : ℝ := by
  classical
  exact if h : v ∈ Set.range f then T.infectionTime (Classical.choose h)
    else x ⟨v, h⟩

/-- The truncation depth `n + d + 1`, where `d` is the largest depth (list length) of a vertex
of the observed tree `T`; it lies strictly beyond every observed vertex. -/
def completionDepth (T : IncludedTree) (n : ℕ) : ℕ :=
  n + T.shape.val.sup List.length + 1

/-- Joint hidden-time density under the original delay model. Hidden cases before the
frontier must remain unsampled by the cutoff; frontier cases are unexamined. -/
noncomputable def generationCompletionIntegrand (π : ℝ) (γ σ : ℝ → ℝ)
    (Tobs : ℝ) (T : IncludedTree) (N : ℕ) (L : PlaneTree)
    (f : Node T.shape → Node L) (x : HiddenNode T.shape L f → ℝ) : ℝ := by
  classical
  let t := completionInfectionTime T L f x
  exact (∏ v : HiddenNode T.shape L f,
      if v.val.val.length < N then 1 - samplingBefore π σ Tobs (t v.val) else 1) *
    ∏ u : Node L, ∏ v ∈ children L u,
      if v ∈ Set.range f then 1 else γ (t v - t u)

/-- Hidden-time integrals are ordinary integrable densities for valid embeddings. -/
def HasIntegrableCompletions (π : ℝ) (γ σ : ℝ → ℝ) (Tobs : ℝ)
    (T : IncludedTree) (n : ℕ) : Prop := by
  classical
  exact ∀ (L : PlaneTree) (f : Node T.shape → Node L),
    IsCompletionEmbedding T.shape L f →
      Integrable (generationCompletionIntegrand π γ σ Tobs T (completionDepth T n) L f)
        volume

/-- Marginal mass of a latent plane-tree truncation, summed over valid placements and
integrated over hidden infection times. Original offspring probabilities are imposed
strictly before the frontier; frontier offspring are left unrestricted. -/
noncomputable def generationCompletionWeight (R r π : ℝ) (γ σ : ℝ → ℝ)
    (Tobs : ℝ) (T : IncludedTree) (n : ℕ) (L : PlaneTree) : ℝ := by
  classical
  let N := completionDepth T n
  exact if ∀ v : Node L, v.val.length ≤ N then
    (∏ u : Node L, if u.val.length < N then nbPmf R r (children L u).card else 1) *
      ∑ f : Node T.shape → Node L,
        if IsCompletionEmbedding T.shape L f then
          ∫ x : HiddenNode T.shape L f → ℝ,
            generationCompletionIntegrand π γ σ Tobs T N L f x
        else 0
    else 0

noncomputable def generationCompletionMass (R r π : ℝ) (γ σ : ℝ → ℝ)
    (Tobs : ℝ) (T : IncludedTree) (n : ℕ) : ℝ :=
  ∑' L : PlaneTree, generationCompletionWeight R r π γ σ Tobs T n L

/-- Branching-process marginal likelihood density obtained by exhausting latent tree
truncations. The root infection time is fixed, with no extinction or inclusion normalization. -/
noncomputable def ongoingTreeLikelihood (R r π : ℝ) (γ σ : ℝ → ℝ)
    (Tobs : ℝ) (T : IncludedTree) : ℝ :=
  observedTimingFactor π γ σ Tobs T *
    sInf (Set.range (generationCompletionMass R r π γ σ Tobs T))

/-- Transmission-tree likelihood for an ongoing outbreak observed until `Tobs`.

The independent negative-binomial branching and delay model has dispersion `r`, mean
`R = r * p / (1 - p)`, and eventual sampling probability `π`. The delay densities are
measurable, nonnegative, supported on nonnegative times, and have integral one.
Every observed vertex has a sampled descendant and temporally consistent observed times, and every
infection and sampling time is at or before `Tobs`.
Exclusion is defined by finite-generation exhaustion. Its recursion and finished-outbreak
limit, and the factorization of the independently defined latent-tree marginal, are
conclusions; no prerequisite wanted theorem is assumed.

The marginal sums original offspring probabilities over latent plane trees and valid
root-, edge-, and order-preserving embeddings, integrating hidden infection times against
the original generation density. Only hidden cases strictly before the generation frontier
must remain unsampled by the cutoff. Frontier cases have unexamined sampling and offspring,
so the limiting construction retains infinite and post-cutoff branches.

Here `σ_t` is the conditional sampling density `samplingDelayBefore`, while `γ_t` is the
unnormalized restriction `restrictedDelay γ`. Zero sampling cutoff mass gives zero
sampled-case density. The likelihood is a density in observed times, conditional on the
fixed root infection time, without extinction or root-inclusion normalization.

Source: X. Didelot, C. Fraser, J. Gardy and C. Colijn, "Genomic infectious disease
epidemiology in partially sampled and ongoing outbreaks", Molecular Biology and Evolution
34 (2017), 997–1007, "Ongoing Outbreak Scenario", Eqs. (8)–(11),
https://doi.org/10.1093/molbev/msw275.
The source does not prove the finite-generation construction of exclusion with its measurability,
bounds and monotone limit, the bound on the cutoff sampling probability, or the latent-tree
construction of the likelihood with its integrability, summability and monotonicity. -/
theorem_wanted ongoingTransmissionTreeLikelihood
    (r p π : ℝ) (hr : 0 < r) (hp : 0 < p) (hp_one : p < 1)
    (hπ : 0 < π) (hπ_one : π ≤ 1) (γ σ : ℝ → ℝ)
    (hγ : IsDelayDensity γ) (hσ : IsDelayDensity σ) (Tobs : ℝ) :
    let R := r * p / (1 - p)
    let ω := ongoingExclusionProbability R r π γ σ Tobs
    let ωbar := generationAverage γ ω
    (∀ t : ℝ, samplingBefore π σ Tobs t ∈ Set.Icc (0 : ℝ) π ∧
      samplingBefore π σ Tobs t = π * ∫ τ in Set.Icc 0 (Tobs - t), σ τ) ∧
    (∀ n : ℕ, Measurable (exclusionApprox R r π γ σ Tobs n) ∧
      ∀ t : ℝ, exclusionApprox R r π γ σ Tobs n t ∈ Set.Icc (0 : ℝ) 1 ∧
        generationAverage γ (exclusionApprox R r π γ σ Tobs n) t ∈
          Set.Icc (0 : ℝ) 1) ∧
    (∀ t : ℝ, Antitone (fun n => exclusionApprox R r π γ σ Tobs n t) ∧
      Tendsto (fun n => exclusionApprox R r π γ σ Tobs n t) atTop (𝓝 (ω t))) ∧
    (Measurable ω ∧ ∀ t : ℝ,
      ω t ∈ Set.Icc (0 : ℝ) 1 ∧ ωbar t ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ t : ℝ, Tobs ≤ t → ω t = 1) ∧
    (∀ t : ℝ, t < Tobs →
      ω t = (1 - samplingBefore π σ Tobs t) * nbPgf R r (ωbar t)) ∧
    Tendsto ω atBot (𝓝 (exclusionProbability R r π)) ∧
    (∀ t : ℝ, ∀ d : ℕ, modifiedOffspring R r (ωbar t) d =
      ∑' m : ℕ, (Nat.choose (d + m) d : ℝ) * nbPmf R r (d + m) * ωbar t ^ m) ∧
    (∀ T : IncludedTree, ObservedBy Tobs T →
      (∀ n : ℕ, HasIntegrableCompletions π γ σ Tobs T n ∧
        Summable (generationCompletionWeight R r π γ σ Tobs T n) ∧
        0 ≤ generationCompletionMass R r π γ σ Tobs T n) ∧
      Antitone (generationCompletionMass R r π γ σ Tobs T) ∧
      Tendsto (generationCompletionMass R r π γ σ Tobs T) atTop
        (𝓝 (sInf (Set.range (generationCompletionMass R r π γ σ Tobs T)))) ∧
      ongoingTreeLikelihood R r π γ σ Tobs T =
        ∏ u : Node T.shape,
          samplingFactor (samplingBefore π σ Tobs (T.infectionTime u))
            (samplingDelayBefore σ Tobs (T.infectionTime u))
            (T.infectionTime u) (T.samplingTime u) *
              modifiedOffspring R r (ωbar (T.infectionTime u))
                (children T.shape u).card *
                  ∏ v ∈ children T.shape u,
                    restrictedDelay γ Tobs (T.infectionTime u)
                      (T.infectionTime v - T.infectionTime u))

end WantedExt.Biology.OngoingTransmissionTreeLikelihood
