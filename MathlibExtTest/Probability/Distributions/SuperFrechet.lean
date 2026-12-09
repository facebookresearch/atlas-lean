/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.SuperFrechet

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathlibExtTest.Probability.Distributions.SuperFrechet

/-- A Fréchet(1) law is super-Fréchet, with `f = id`. -/
example (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hpos : ∀ x : ℝ, 0 < x → cdf ν x = Real.exp (-1 / x))
    (hnonpos : ∀ x : ℝ, x ≤ 0 → cdf ν x = 0) : ν ∈ superFrechetClass :=
  ⟨inferInstance, ν, id, inferInstance, hpos, hnonpos, strictMonoOn_id,
    convexOn_id (convex_Ici 0), fun _ hx => hx, rfl,
    { aemeasurable := measurable_id.aemeasurable, map_eq := Measure.map_id }⟩

/-- A super-Fréchet law is a probability law. -/
example (μ : Measure ℝ) (h : μ ∈ superFrechetClass) : IsProbabilityMeasure μ := h.1

end MathlibExtTest.Probability.Distributions.SuperFrechet
