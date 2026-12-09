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
# Pairwise coalescence time of the Gaussian SLFV lineage pair

The exact identities of Wirtz and Guindon for the coalescence time `T₀` of two lineages of the
Gaussian spatial Λ-Fleming–Viot process, stated together for the lineage pair with exactly
Gaussian parental jumps (`pairGenerator` with `gaussianParentLaw θ`, the high-density limit of
the source): the hazard representation, the survival-restricted Laplace transform `𝓜_t(s)` with
its exact equation in `t` and the moment equations for `E[Z_t 𝟙{T₀ > t}]` and
`E[Z_t² 𝟙{T₀ > t}]`, the Cox description through the non-coalescing pair, and the hazard
representation on a bounded habitat. Several conjuncts are proved in
`Domains.Biology.PopulationGenetics.Coalescent.SpatialLFVPairwiseCoalescence`; the moment
equations, the conditional moments as one-sided derivatives of `𝓜_t` at `0`, and the Cox
description are not.

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002; equation numbers as in arXiv:2109.05833v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

namespace Domains.Biology.PopulationGenetics.Coalescent.SpatialLFVPairwiseCoalescenceWanted

open Domains.Biology.PopulationGenetics.Coalescent.SpatialLFVPairwiseCoalescence

/-- **Pairwise coalescence time of the Gaussian SLFV lineage pair.** Let `λ ≥ 0`,
`0 ≤ u₀ ≤ 1`, `θ ≠ 0` and `Δ = 2π θ² u₀`. Let `κ` be transition laws of the lineage pair on
`ℝ²` with exactly Gaussian parental jumps (`gaussianParentLaw θ`) started from `x₀, y₀`;
write `Z = D / (4θ²)` for the standardized squared distance (`0` once coalesced),
`𝓜_t(s) = E[e^{-s Z_t} 𝟙{T₀ > t}]` and `m_k(t) = E[Z_t^k 𝟙{T₀ > t}]`. Let `Y` be a
non-coalescing pair process from `x₀, y₀` on a probability space, and `κ_A` transition laws of
the lineage pair with Gaussian parental jumps on a habitat `A` with `0 < |A| < ∞`, started
from `x₀, y₀`. Then for every `t ≥ 0`:
* (hazard representation) `Pr(T₀ > t) = exp(-π θ² u₀² λ ∫_0^t 𝓜_u(1) / 𝓜_u(0) du)`;
* `Pr(T₀ ≤ t) = 1 - 𝓜_t(0)`;
* `∂_s^k 𝓜_t(0) / 𝓜_t(0) = E[(-Z_t)^k | T₀ > t]` for every `k`, with the derivatives at `s = 0`
  taken from the right (`𝓜_t(s)` is finite for `s ≥ 0`);
* for `t > 0` and `s ≥ 0`, `∂_t 𝓜_t(s) = 2Δλ (𝓜_t(s/(1+s))/(1+s) - 𝓜_t(s)
  - 2u₀ 𝓜_t(1+s/(3s+4))/(3s+4)) + (Δλu₀/2) 𝓜_t(1+s)`;
* for `t > 0`, `∂_t m_1(t) = 2Δλ (𝓜_t(0) - (u₀/8)(3 𝓜_t(1) + ∂_s 𝓜_t(1)))`;
* for `t > 0`, `∂_t m_2(t) = 4Δλ (𝓜_t(0) + 2 m_1(t)) - (9u₀/8) Δλ 𝓜_t(1)
  + (u₀/8) Δλ (6 ∂_s 𝓜_t(1) + (7/2) ∂_s² 𝓜_t(1))`;
* (Cox description) `Pr(T₀ > t) = E[exp(-∫_0^t π θ² u₀² λ exp(-‖Y¹_u - Y²_u‖² / (4θ²)) du)]`;
* (bounded habitat) `log Pr_A(T₀ > t) = -∫_0^t E[λ|A| u₀² exp(-(‖X_u - Z‖² + ‖Y_u - Z‖²) / (2θ²))
  | T₀ > u] du`, with `Z` uniform on `A` (`uniformPairHitProbability`).

Source: J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial
Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28,
doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1), Section 3, Eqs. (20)–(26), and
Section 4, Eqs. (30)–(31), (34)–(37), (48)–(49), with `u₀` kept general. -/
theorem_wanted pairCoalescenceTime_identities {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ} {lam u₀ θ : ℝ}
    (hlam : 0 ≤ lam) (hu₀ : 0 ≤ u₀) (hu₁ : u₀ ≤ 1) (hθ : θ ≠ 0) {x₀ y₀ : Plane}
    {κ : ℝ → Measure PairState}
    (hκ : IsPairTransitionFamily (pairGenerator lam u₀ θ (gaussianParentLaw θ))
      (.inl (x₀, y₀)) κ)
    {Y : ℝ → Ω → Plane × Plane}
    (hY : IsNonCoalescingPairProcess lam u₀ θ (gaussianParentLaw θ) x₀ y₀ μ ℱ Y)
    {A : Set Plane} (hA0 : volume A ≠ 0) (hAtop : volume A ≠ ⊤) {κA : ℝ → Measure PairState}
    (hκA : IsPairTransitionFamily (pairGeneratorOn A lam u₀ θ (gaussianParentLaw θ))
      (.inl (x₀, y₀)) κA)
    {t : ℝ} (ht : 0 ≤ t) :
    let Z : PairState → ℝ := fun st => pairSqDist st / (4 * θ ^ 2)
    let M : ℝ → ℝ → ℝ := fun u => survivalMGF (κ u) Z notCoalesced
    let Δ : ℝ := 2 * π * θ ^ 2 * u₀
    (κ t).real notCoalesced =
        exp (-(π * θ ^ 2 * u₀ ^ 2 * lam * ∫ u in 0..t, M u 1 / M u 0)) ∧
      (κ t).real notCoalescedᶜ = 1 - M t 0 ∧
      (∀ k : ℕ, iteratedDerivWithin k (M t) (Set.Ici 0) 0 / M t 0 =
          (∫ st in notCoalesced, (-Z st) ^ k ∂κ t) / (κ t).real notCoalesced) ∧
      (0 < t → ∀ s, 0 ≤ s → HasDerivAt (fun u => M u s) (laplaceRHS lam u₀ θ (M t) s) t) ∧
      (0 < t → HasDerivAt (fun u => ∫ st in notCoalesced, Z st ∂κ u)
        (2 * Δ * lam * (M t 0 - u₀ / 8 * (3 * M t 1 + deriv (M t) 1))) t) ∧
      (0 < t → HasDerivAt (fun u => ∫ st in notCoalesced, Z st ^ 2 ∂κ u)
        (4 * Δ * lam * (M t 0 + 2 * ∫ st in notCoalesced, Z st ∂κ t) -
            9 * u₀ / 8 * Δ * lam * M t 1 +
          u₀ / 8 * Δ * lam * (6 * deriv (M t) 1 + 7 / 2 * iteratedDeriv 2 (M t) 1)) t) ∧
      (κ t).real notCoalesced = ∫ ω, exp (-integratedIntensity
        (fun u => pairCoalescenceRate lam u₀ θ (‖(Y u ω).1 - (Y u ω).2‖ ^ 2)) t) ∂μ ∧
      log ((κA t).real notCoalesced) = -∫ u in 0..t,
        (∫ st in notCoalesced, Sum.elim
            (fun p => lam * volume.real A * uniformPairHitProbability u₀ θ A p.1 p.2)
            (fun _ => 0) st ∂κA u) /
          (κA u).real notCoalesced

end Domains.Biology.PopulationGenetics.Coalescent.SpatialLFVPairwiseCoalescenceWanted
