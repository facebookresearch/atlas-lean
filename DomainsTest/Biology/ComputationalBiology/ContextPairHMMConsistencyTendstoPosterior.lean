/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.ContextPairHMMConsistencyTendstoPosterior

/-!
# Posterior mean squared error

For every bounded continuous observable, its posterior mean squared deviation from its value at
the true parameter converges almost surely to zero.
-/

open MeasureTheory Filter Topology
open Cslib.Bioinformatics.HMM Cslib.Bioinformatics.HMM.ContextPairHMM
open WantedExt.Biology.ComputationalBiology.ContextPairHMMConsistencyWanted

example {α : Type*} [Fintype α] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {θ₀ : Param α} (h₀ : InThetaZero θ₀)
    {e : Ω → ℕ → PairState} {x y : Ω → ℕ → α} (hlaw : IsPathLaw θ₀ P e x y)
    {B : Type*} [TopologicalSpace B] [MeasurableSpace B] [OpensMeasurableSpace B]
    (θb : B → Param α) (hθb : ContinuousParam θb)
    (hΘ : ∀ β, (θb β).IsStochastic ∧ (θb β).Identifiable) {δ : ℝ} (hδ : 0 < δ)
    (hcomp : IsCompact {β | (θb β).Ge δ}) {β₀ : B} (hβ₀ : θb β₀ = θ₀) (hβ₀δ : (θb β₀).Ge δ)
    (W : B → ℝ)
    (hW : ∀ β, (θb β).Ge δ →
      Tendsto (fun t : ℕ => (∫ ω, (θb β).pathCriterion (e ω) (x ω) (y ω) t ∂P) / t) atTop
        (𝓝 (W β)))
    (huniq : ∀ β, (θb β).Ge δ → β ≠ β₀ → W β < W β₀) (ν : Measure B) [IsProbabilityMeasure ν]
    (hν : ν {β | ¬ (θb β).Ge δ} = 0) (hνpos : ∀ U ∈ 𝓝 β₀, 0 < ν U)
    (m : BoundedContinuousFunction B ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ =>
      let A := pathAlignment (e ω) (x ω) (y ω) t
      let Q := fun β => (θb β).toHMM.likelihood (A.filterMap Prod.fst) (A.filterMap Prod.snd)
      (∫ β, (m β - m β₀) ^ 2 * Q β ∂ν) / ∫ β, Q β ∂ν) atTop (𝓝 0) := by
  filter_upwards [tendsto_posterior P h₀ hlaw θb hθb hΘ hδ hcomp hβ₀ hβ₀δ W hW huniq
    ν hν hνpos] with ω hω
  simpa [pow_apply, sub_apply, BoundedContinuousFunction.const_apply'] using
    hω ((m - BoundedContinuousFunction.const B (m β₀)) ^ (2 : ℕ))
