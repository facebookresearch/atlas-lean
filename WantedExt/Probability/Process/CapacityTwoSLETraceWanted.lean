/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BrownianMotion.CapacityTwoSLETrace

@[expose] public section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set StatMech.SLE
open UpperHalfPlane (upperHalfPlaneSet)

namespace MathlibExt.Probability.CapacityTwoSLETraceWanted

/-- **Capacity-two chordal Loewner trace and Hausdorff gauge.** The defining characterization
of the surviving domain, inverse conformal mapping witness, Brownian-driven ordinary chordal
SLE, gauge and closed trace segment. Time derivatives use the extension `u ↦ g u.toNNReal z`;
the capacity limit is taken within the surviving domain. Ordinary SLE requires measurable
evaluations and an almost-sure whole-path witness, with no separate restriction on `κ`.
Gauge validity is separate from the measure construction, which accepts every real function;
finite radii use the nonnegative embedding, and empty covering sets have zero cost.
Source: OpenAI, `SLELowerPositivity.lean`, lines 13–69:
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SLELowerPositivity.lean#L13-L69 -/
theorem_wanted capacityTwoSLETrace_spec {Ω : Type*} [MeasurableSpace Ω]
    (U : ℝ≥0 → ℝ) (γ : ℝ≥0 → ℂ) (g f : ℝ≥0 → ℂ → ℂ)
    (κ : ℝ) (Γ : Ω → ℝ≥0 → ℂ) (P : Measure Ω) (h : ℝ → ℝ)
    (s t : ℝ≥0) (S : Set ℂ) :
    traceSegment γ s t = γ '' Icc s t ∧
    (traceSurvivingDomain γ t =
      {z ∈ upperHalfPlaneSet \ traceSegment γ 0 t |
        ¬ Bornology.IsBounded
          (connectedComponentIn (upperHalfPlaneSet \ traceSegment γ 0 t) z)}) ∧
    (IsCapacityTwoWitness U γ g f ↔
      Continuous γ ∧
      γ 0 = 0 ∧
      (∀ u : ℝ≥0, γ u ∈ closedUpperHalfPlane) ∧
      (∀ u : ℝ≥0, DifferentiableOn ℂ (g u) (traceSurvivingDomain γ u)) ∧
      (∀ u : ℝ≥0, DifferentiableOn ℂ (f u) upperHalfPlaneSet) ∧
      (∀ u : ℝ≥0, MapsTo (g u) (traceSurvivingDomain γ u) upperHalfPlaneSet) ∧
      (∀ u : ℝ≥0, MapsTo (f u) upperHalfPlaneSet (traceSurvivingDomain γ u)) ∧
      (∀ u : ℝ≥0, LeftInvOn (f u) (g u) (traceSurvivingDomain γ u)) ∧
      (∀ u : ℝ≥0, RightInvOn (f u) (g u) upperHalfPlaneSet) ∧
      EqOn (g 0) id upperHalfPlaneSet ∧
      (∀ u : ℝ≥0, ∀ z ∈ traceSurvivingDomain γ u,
        HasDerivWithinAt (fun v : ℝ => g v.toNNReal z)
          (2 / (g u z - (U u : ℂ))) (Ici 0) (u : ℝ)) ∧
      (∀ u : ℝ≥0, Tendsto (fun z => z * (g u z - z))
        (cocompact ℂ ⊓ 𝓟 (traceSurvivingDomain γ u)) (𝓝 (2 * (u : ℂ)))) ∧
      (∀ u : ℝ≥0, Tendsto (fun y : ℝ => f u ((U u : ℂ) + (y : ℂ) * Complex.I))
        (𝓝[>] 0) (𝓝 (γ u)))) ∧
    (IsCapacityTwoTrace U γ ↔
      ∃ g' f' : ℝ≥0 → ℂ → ℂ, IsCapacityTwoWitness U γ g' f') ∧
    (IsOrdinaryChordalSLE κ Γ P ↔
      (∀ u : ℝ≥0, Measurable (fun ω => Γ ω u)) ∧
      ∃ B : ℝ≥0 → Ω → ℝ, IsBrownianReal B P ∧
        ∀ᵐ ω ∂P, IsCapacityTwoTrace (fun u => Real.sqrt κ * B u ω) (Γ ω)) ∧
    (IsSLEGauge h ↔
      ContinuousOn h (Ici 0) ∧ MonotoneOn h (Ici 0) ∧
        h 0 = 0 ∧ ∀ r : ℝ, 0 < r → 0 < h r) ∧
    (sleHausdorffGauge h = Measure.mkMetric (fun r => ENNReal.ofReal (h r.toReal))) ∧
    (∀ r : ℝ≥0, ENNReal.ofReal (h (r : ℝ≥0∞).toReal) = ENNReal.ofReal (h (r : ℝ))) ∧
    (sleHausdorffGauge h S =
      ⨆ (r : ℝ≥0∞) (_ : 0 < r),
        ⨅ (v : ℕ → Set ℂ) (_ : S ⊆ iUnion v) (_ : ∀ n, Metric.ediam (v n) ≤ r),
          ∑' n, ⨆ _ : (v n).Nonempty, ENNReal.ofReal (h (Metric.ediam (v n)).toReal))

end MathlibExt.Probability.CapacityTwoSLETraceWanted
