/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.SpatialMutationModel
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw

/-!
# Limit theorems for the spatial mutation model with increasing rates

The six limit theorems of Chao and Schweinsberg for the model of
`Domains.Biology.CancerGenomics.SpatialMutationModel`: cells on the torus of volume `N`,
independent Poisson mutation processes of rates `μ_i` per unit volume (`IsSpatialMutationModel`),
mutant balls growing at speed `α`, and asymptotically increasing rates
`μ_1 ≲ μ_2 ≲ ⋯` (`AsympIncreasing`). All limits are taken as `N → ∞`.

* **Slow mutation** (Theorem 1): if `μ_1 ≪ α / N^{(d+1)/d}` and `μ_i / μ_1 → c_i ∈ (0, ∞]`,
  then `N μ_1 σ_k` converges in distribution to a sum of independent exponential variables.
* **Fast later mutations** (Theorem 2): if `μ_1 ≫ α / N^{(d+1)/d}` and
  `μ_2 ≫ (N μ_1)^{d+1} / α^d`, then `N μ_1 σ_k` converges in distribution to `Exp(1)`.
* **Nucleation** (Theorem 3) and **mixed** (Theorem 4) regimes: `P(σ_k > β_k t)` and
  `P(σ_k > β_l t)` converge to `nucleationLimit`.
* **Distances between mutations** (Theorems 5 and 6): `P(D_{j,k} / (α κ_{j+1}) ≤ s)` converges
  to `radiusCDF d s`.

## References

* B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
  J. Appl. Probab. 60(4) (2023) 1157–1180, <https://doi.org/10.1017/jpr.2022.120>; numbering as
  in arXiv:2108.09590v1, Theorems 1–6.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open Domains.Biology.CancerGenomics.SpatialMutationModel

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.SpatialMutationModelWanted

/-- **Waiting time for `k` mutations under slow mutation** (Theorem 1 of the source). Let
`d ≥ 1`, let `α N > 0` and `μ N i > 0` for all `N` and all `i ≥ 1`, let `η` be a spatial mutation
model under the probability measure `P` (`IsSpatialMutationModel`) whose rates increase
asymptotically (`AsympIncreasing`, equation (2)), and let `μ_1 ≪ α / N^{(d+1)/d}`. Let `k ∈ ℕ`
and `c i ∈ (0, ∞]` with `μ_i / μ_1 → c i` for every `i ∈ {1, …, k}`. Let `W 1, …, W k` be
independent random variables under a probability measure `P'`, `W i` exponential of rate
`c i` (`expMeasure`) when `c i < ∞` and `W i = 0` when `c i = ∞`. Then `N μ_1 σ_k` converges in
distribution to `W 1 + ⋯ + W k`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Theorem 1. -/
theorem_wanted tendstoInDistribution_waitingTime_slow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {α : ℕ → ℝ}
    (hα : ∀ N, 0 < α N) {μ : ℕ → ℕ → ℝ} (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    {η : ℕ → ℕ → Ω → Measure (SpaceTime d)} (hM : IsSpatialMutationModel P d μ η)
    (hinc : AsympIncreasing μ) (hslow : MuchLess (fun N => μ N 1) (fillingThreshold d α))
    {k : ℕ} {c : ℕ → ℝ≥0∞} (hc : ∀ i ∈ Finset.Icc 1 k, 0 < c i ∧
      Tendsto (fun N => ENNReal.ofReal (μ N i / μ N 1)) atTop (𝓝 (c i)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : ℕ → Ω' → ℝ} (hWind : iIndepFun (fun i : Finset.Icc 1 k => W i) P')
    (hWexp : ∀ i ∈ Finset.Icc 1 k, c i ≠ ⊤ → HasLaw (W i) (expMeasure (c i).toReal) P')
    (hWzero : ∀ i ∈ Finset.Icc 1 k, c i = ⊤ → W i = 0) :
    TendstoInDistribution (fun (N : ℕ) ω => (N : ℝ) * μ N 1 * waitingTime α η N k ω) atTop
      (fun ω' => ∑ i ∈ Finset.Icc 1 k, W i ω') (fun _ => P) P'

/-- **Waiting time for `k` mutations when later mutations are fast** (Theorem 2 of the source).
Let `d ≥ 1`, let `α N > 0` and `μ N i > 0` for all `N` and all `i ≥ 1`, let `η` be a spatial
mutation model under the probability measure `P` (`IsSpatialMutationModel`) whose rates increase
asymptotically (`AsympIncreasing`, equation (2)), and let `μ_1 ≫ α / N^{(d+1)/d}` and
`μ_2 ≫ (N μ_1)^{d+1} / α^d`. Let `k ≥ 2` and let `W` have the exponential law of rate `1` under
a probability measure `P'`. Then `N μ_1 σ_k` converges in distribution to `W`.

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Theorem 2. -/
theorem_wanted tendstoInDistribution_waitingTime_fast {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {α : ℕ → ℝ}
    (hα : ∀ N, 0 < α N) {μ : ℕ → ℕ → ℝ} (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    {η : ℕ → ℕ → Ω → Measure (SpaceTime d)} (hM : IsSpatialMutationModel P d μ η)
    (hinc : AsympIncreasing μ) (hfill : MuchGreater (fun N => μ N 1) (fillingThreshold d α))
    (hsweep : MuchGreater (fun N => μ N 2) (sweepThreshold d α μ)) {k : ℕ} (hk : 2 ≤ k)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → ℝ} (hW : HasLaw W (expMeasure 1) P') :
    TendstoInDistribution (fun (N : ℕ) ω => (N : ℝ) * μ N 1 * waitingTime α η N k ω) atTop W
      (fun _ => P) P'

/-- **Waiting time for `k` mutations in the nucleation regime** (Theorem 3 of the source). Let
`d ≥ 1`, let `α N > 0` and `μ N i > 0` for all `N` and all `i ≥ 1`, let `η` be a spatial mutation
model under the probability measure `P` (`IsSpatialMutationModel`) whose rates increase
asymptotically (`AsympIncreasing`, equation (2)), let `k ≥ 2`, and let `μ_1 ≫ α / N^{(d+1)/d}`
and `μ_k ≪ 1 / (α^d β_{k-1}^{d+1})`. Then for every `t > 0`,
`P(σ_k > β_k t) → exp(-γ_d^{k-1} (d!)^{k-1} t^{(k-1)d+k} / ((k-1)d+k)!)` (`nucleationLimit`).

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Theorem 3. -/
theorem_wanted tendsto_waitingTime_nucleation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {α : ℕ → ℝ}
    (hα : ∀ N, 0 < α N) {μ : ℕ → ℕ → ℝ} (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    {η : ℕ → ℕ → Ω → Measure (SpaceTime d)} (hM : IsSpatialMutationModel P d μ η)
    (hinc : AsympIncreasing μ) {k : ℕ} (hk : 2 ≤ k)
    (hfill : MuchGreater (fun N => μ N 1) (fillingThreshold d α))
    (hnuc : MuchLess (fun N => μ N k) (nucleationThreshold d α μ (k - 1))) {t : ℝ}
    (ht : 0 < t) :
    Tendsto (fun N => P.real {ω | beta d α μ k N * t < waitingTime α η N k ω}) atTop
      (𝓝 (nucleationLimit d k t))

/-- **Waiting time for `k` mutations in the mixed regime** (Theorem 4 of the source). Let
`d ≥ 1`, let `α N > 0` and `μ N i > 0` for all `N` and all `i ≥ 1`, let `η` be a spatial mutation
model under the probability measure `P` (`IsSpatialMutationModel`) whose rates increase
asymptotically (`AsympIncreasing`, equation (2)), and let `μ_1 ≫ α / N^{(d+1)/d}`. Let `l` be the
largest nucleation index (the greatest element of `nucleationSet`, equation (7)), with
`2 ≤ l < k`, and let `μ_{l+1} ≫ 1 / (α^d β_l^{d+1})`. Then for every `t > 0`,
`P(σ_k > β_l t) → exp(-γ_d^{l-1} (d!)^{l-1} t^{(l-1)d+l} / ((l-1)d+l)!)` (`nucleationLimit`).

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Theorem 4. -/
theorem_wanted tendsto_waitingTime_mixed {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {α : ℕ → ℝ}
    (hα : ∀ N, 0 < α N) {μ : ℕ → ℕ → ℝ} (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    {η : ℕ → ℕ → Ω → Measure (SpaceTime d)} (hM : IsSpatialMutationModel P d μ η)
    (hinc : AsympIncreasing μ) (hfill : MuchGreater (fun N => μ N 1) (fillingThreshold d α))
    {l k : ℕ} (hl : IsGreatest (nucleationSet d α μ) l) (hl2 : 2 ≤ l) (hlk : l < k)
    (hnext : MuchGreater (fun N => μ N (l + 1)) (nucleationThreshold d α μ l)) {t : ℝ}
    (ht : 0 < t) :
    Tendsto (fun N => P.real {ω | beta d α μ l N * t < waitingTime α η N k ω}) atTop
      (𝓝 (nucleationLimit d l t))

/-- **Distance between first mutations when later mutations are fast** (Theorem 5 of the
source). Let `d ≥ 1`, let `α N > 0` and `μ N i > 0` for all `N` and all `i ≥ 1`, let `η` be a
spatial mutation model under the probability measure `P` (`IsSpatialMutationModel`) whose rates
increase asymptotically (`AsympIncreasing`, equation (2)), let `μ_2 ≪ μ_3 ≪ μ_4 ≪ ⋯`
(equation (10)), and let `μ_1 ≫ α / N^{(d+1)/d}` and `μ_2 ≫ (N μ_1)^{d+1} / α^d`. Let
`1 ≤ j < k`. Then for every `s > 0`, `P(D_{j,k} / (α κ_{j+1}) ≤ s)` converges to
`∫_0^∞ γ_d min(t, s)^d exp(-γ_d t^{d+1} / (d+1)) dt` (`radiusCDF`).

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Theorem 5. -/
theorem_wanted tendsto_firstMutationDistance_fast {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {α : ℕ → ℝ}
    (hα : ∀ N, 0 < α N) {μ : ℕ → ℕ → ℝ} (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    {η : ℕ → ℕ → Ω → Measure (SpaceTime d)} (hM : IsSpatialMutationModel P d μ η)
    (hinc : AsympIncreasing μ)
    (hsep : ∀ i, 2 ≤ i → MuchLess (fun N => μ N i) (fun N => μ N (i + 1)))
    (hfill : MuchGreater (fun N => μ N 1) (fillingThreshold d α))
    (hsweep : MuchGreater (fun N => μ N 2) (sweepThreshold d α μ)) {j k : ℕ} (hj : 1 ≤ j)
    (hjk : j < k) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun N => P.real {ω | firstMutationDistance α η N j k ω /
      (α N * kappa d α μ (j + 1) N) ≤ s}) atTop (𝓝 (radiusCDF d s))

/-- **Distance between first mutations in the mixed regime** (Theorem 6 of the source). Let
`d ≥ 1`, let `α N > 0` and `μ N i > 0` for all `N` and all `i ≥ 1`, let `η` be a spatial mutation
model under the probability measure `P` (`IsSpatialMutationModel`) whose rates increase
asymptotically (`AsympIncreasing`, equation (2)), and let `μ_1 ≫ α / N^{(d+1)/d}`. Let `l` be the
largest nucleation index (the greatest element of `nucleationSet`, equation (7)), with `l ≥ 2`,
let `μ_{l+1} ≫ 1 / (α^d β_l^{d+1})` and `μ_{l+1} ≪ μ_{l+2} ≪ ⋯` (equation (11)), and let
`l ≤ j < k`. Then for every `s > 0`, `P(D_{j,k} / (α κ_{j+1}) ≤ s)` converges to
`∫_0^∞ γ_d min(t, s)^d exp(-γ_d t^{d+1} / (d+1)) dt` (`radiusCDF`).

Source: B. Chao and J. Schweinsberg, "A spatial mutation model with increasing mutation rates",
J. Appl. Probab. 60(4) (2023) 1157–1180 (arXiv:2108.09590v1), Theorem 6. -/
theorem_wanted tendsto_firstMutationDistance_mixed {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {α : ℕ → ℝ}
    (hα : ∀ N, 0 < α N) {μ : ℕ → ℕ → ℝ} (hμ : ∀ N i, 1 ≤ i → 0 < μ N i)
    {η : ℕ → ℕ → Ω → Measure (SpaceTime d)} (hM : IsSpatialMutationModel P d μ η)
    (hinc : AsympIncreasing μ) (hfill : MuchGreater (fun N => μ N 1) (fillingThreshold d α))
    {l : ℕ} (hl : IsGreatest (nucleationSet d α μ) l) (hl2 : 2 ≤ l)
    (hnext : MuchGreater (fun N => μ N (l + 1)) (nucleationThreshold d α μ l))
    (hsep : ∀ i, l + 1 ≤ i → MuchLess (fun N => μ N i) (fun N => μ N (i + 1))) {j k : ℕ}
    (hlj : l ≤ j) (hjk : j < k) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun N => P.real {ω | firstMutationDistance α η N j k ω /
      (α N * kappa d α μ (j + 1) N) ≤ s}) atTop (𝓝 (radiusCDF d s))

end WantedExt.Biology.CancerGenomics.SpatialMutationModelWanted
