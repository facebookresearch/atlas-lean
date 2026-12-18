/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.ContextPairHMMConsistencyLimitLeLimitTrue

/-!
# Strict separation of expected path criteria

The strict comparison applies when the models have different first-letter laws
and both emission kernels have the prescribed marginals.
-/

open MeasureTheory Filter Topology
open Cslib.Bioinformatics.HMM Cslib.Bioinformatics.HMM.ContextPairHMM
open WantedExt.Biology.ComputationalBiology.ContextPairHMMConsistencyWanted

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {θ₀ θ : Param Bool} (h₀ : InThetaZero θ₀) (hθ : InThetaZero θ)
    {e : Ω → ℕ → PairState} {x y : Ω → ℕ → Bool} (hlaw : IsPathLaw θ₀ P e x y)
    (hm₀ : θ₀.HasMarginals) (hm : θ.HasMarginals) (hdiff : θ.f true ≠ θ₀.f true) :
    ∃ d < 0, Tendsto (fun t : ℕ =>
      ((∫ ω, θ.pathCriterion (e ω) (x ω) (y ω) t ∂P) -
        (∫ ω, θ₀.pathCriterion (e ω) (x ω) (y ω) t ∂P)) / t) atTop (𝓝 d) := by
  obtain ⟨w, w₀, hw, hw₀, _, hstrict⟩ := limit_le_limit_true P h₀ hθ hlaw
  have hf : θ.f ≠ θ₀.f := fun h => hdiff (congrFun h true)
  exact ⟨w - w₀, sub_neg.mpr (hstrict (Or.inr ⟨hm₀, hm, Or.inl hf⟩)),
    by simpa only [sub_div] using hw.sub hw₀⟩
