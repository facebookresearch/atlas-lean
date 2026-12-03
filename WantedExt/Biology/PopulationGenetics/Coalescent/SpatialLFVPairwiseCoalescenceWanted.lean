/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.SpatialLFVPairwiseCoalescence

/-!
# The Cox description of the Gaussian SLFV pair coalescence time

For the Gaussian spatial Λ-Fleming–Viot lineage pair (`pairGenerator` with exactly Gaussian
parental jumps, `gaussianParentLaw θ`), whose total jump rate is at most `4π θ² u₀ λ`, the
coalescence time has the law of the first point
of a Poisson process with intensity `ρ*(δ(u)) = π θ² u₀² λ exp(-δ(u) / (4θ²))` along the squared
distance `δ` of the non-coalescing pair, in which events hitting both lineages are discarded
(`nonCoalescingGenerator`): `Pr(T₀ > t) = E[exp(-∫_0^t ρ*(δ(u)) du)]` (source Section 3.2,
Eqs. (22)–(24)). With `ProbabilityTheory.IsCoxConstruction.measureReal_le` this is the source's
two-stage description of the coalescence time.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002; equation numbers as in arXiv:2109.05833v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Domains.Biology.PopulationGenetics.Coalescent.SpatialLFVPairwiseCoalescenceWanted

open Domains.Biology.PopulationGenetics.Coalescent.SpatialLFVPairwiseCoalescence

/-- **Cox description of the Gaussian SLFV pair coalescence time.** Let `λ ≥ 0`, `0 ≤ u₀ ≤ 1`
and `θ ≠ 0`, let `κ` be transition laws of the coalescing lineage pair started from `x₀, y₀`,
and let `Y` be a non-coalescing pair process from the same positions on a probability space.
Then for every `t ≥ 0` the probability that the pair has not coalesced by time `t` is
`Pr(T₀ > t) = E[exp(-∫_0^t π θ² u₀² λ exp(-‖Y¹_u - Y²_u‖² / (4θ²)) du)]`.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1),
Section 3.2, Eqs. (22)–(24). -/
theorem_wanted survival_eq_integral_exp_neg_integratedIntensity {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}
    {lam u₀ θ : ℝ} (hlam : 0 ≤ lam) (hu₀ : 0 ≤ u₀) (hu₁ : u₀ ≤ 1) (hθ : θ ≠ 0)
    {x₀ y₀ : Plane} {κ : ℝ → Measure PairState}
    (hκ : IsPairTransitionFamily (pairGenerator lam u₀ θ (gaussianParentLaw θ))
      (.inl (x₀, y₀)) κ)
    {Y : ℝ → Ω → Plane × Plane}
    (hY : IsNonCoalescingPairProcess lam u₀ θ (gaussianParentLaw θ) x₀ y₀ μ ℱ Y) {t : ℝ}
    (ht : 0 ≤ t) :
    (κ t).real notCoalesced = ∫ ω, Real.exp (-integratedIntensity
      (fun u => pairCoalescenceRate lam u₀ θ (‖(Y u ω).1 - (Y u ω).2‖ ^ 2)) t) ∂μ

end Domains.Biology.PopulationGenetics.Coalescent.SpatialLFVPairwiseCoalescenceWanted
