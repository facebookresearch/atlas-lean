/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.SpatialMutationWaitingTimes
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic

/-!
# Critical scaling limit of spatial mutation waiting times

In the spatial mutation model of Foo, Leder and Schweinsberg on the flat torus `Torus L d` of
volume `N = L^d` (`Domains.Biology.CancerGenomics.SpatialMutationWaitingTimes.IsMutationModel`),
mutant regions grow at speed `α` and the opportunities for the `i`-th mutation arrive at rate
`μ_i` per unit volume and time. Let `σ_k` be the waiting time for `k` mutations
(`waitingTime`), and let `Z_{d,k}(c_1, …, c_k)` be the waiting time for `k` mutations of the
model on the unit torus `Torus 1 d` with speed `1` and rates `c_1, …, c_k`.

The four statements of this module take `d ≥ 1` and positive rates, speeds and volumes
throughout. They are:

* `tendstoInDistribution_waitingTime_critical`: for `k ≥ 2`, if `μ_i N^{(d+1)/d} / α → c_i`
  for every `i ≤ k`, then `α σ_k / N^{1/d}` converges in distribution to `Z_{d,k}(c_1, …, c_k)`;
* `tendstoInDistribution_waitingTime_two`: if `μ_1 N^{(d+1)/d} / α → c_1` and
  `μ_2 α^d / (N μ_1)^{d+1} → c_2`, then `α σ_2 / N^{1/d}` converges in distribution to
  `Z_{d,2}(c_1, c_2 c_1^{d+1})`;
* `waitingTime_stochastic_bounds`: for `k ≥ 1` and independent exponential `W_i` of rates
  `c_i`, `∑ W_i ⪯ Z_{d,k}(c_1, …, c_k) ⪯ (k - 1) √d / 2 + ∑ W_i` in the stochastic order;
* `tendsto_waitingTime_cdf_div_pow`: for `k ≥ 1`, as `t` tends to `0` with `t > 0`,
  `t^{-((k-1)d+k)} P(Z_{d,k} ≤ t) → (d!)^{k-1} γ_d^{k-1} c_1 ⋯ c_k / ((k-1)d+k)!`, where
  `γ_d` is the volume of the Euclidean unit ball of `ℝ^d`.

The proved part of the argument is in
`Domains.Biology.CancerGenomics.SpatialMutationWaitingTimes`: the exact rescaling of the model
to the unit torus (`IsMutationModel.rescale`), the rate identity behind the second statement
(`tendsto_rate_two`), and the two pathwise comparisons behind the stochastic bounds
(`instantSweepTime_le_waitingTime`, `waitingTime_le_delayedSweepTime_unitTorus`). What remains
is Poisson process theory: the uniqueness of the law of the waiting time and its continuity in
the rates, the laws of the comparison times, and the small-time expansion.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Section 3 (Case 3 for `k ≥ 3`), Theorem 12, Corollary 13 and
Propositions 14 and 15.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.SpatialMutationWaitingTimesWanted

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.CancerGenomics.SpatialMutationWaitingTimes

open scoped ENNReal NNReal

/-- **Critical scaling limit of the waiting time for `k` mutations.** Let `d ≥ 1`, `k ≥ 2` and
`c_1, …, c_k > 0` (`c i` for `i : Fin k`). For each `n`, let `N n > 0` be the volume of the
torus `Torus L d` of side `L = (N n)^{1/d}`, let the speed `α n` and the rates `μ n i` be
positive, and let `M n` be the model on that torus with rates `μ n` under a probability measure
`P n` (`IsMutationModel`). Let `M'` be the model on the unit torus `Torus 1 d` with rates `c`
under a probability measure `P'`. Assume `N n → ∞` and
`μ n i (N n)^{(d+1)/d} / α n → c i` for every `i`. Then the rescaled waiting times
`(α n / (N n)^{1/d}) σ_k`, with `σ_k` for speed `α n`, converge in distribution to the waiting
time `Z_{d,k}(c_1, …, c_k)` of `M'` for speed `1`; in particular all of them are a.e.
measurable.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Theorem 12, and Section 3 (Case 3, `μ_i = μ ≍ α / N^{(d+1)/d}`). -/
public theorem_wanted tendstoInDistribution_waitingTime_critical {d k : ℕ} (hd : 1 ≤ d)
    (hk : 2 ≤ k) {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) {N α : ℕ → ℝ} {μ : ℕ → Fin k → ℝ}
    (hN : ∀ n, 0 < N n) (hNtop : Tendsto N atTop atTop) (hα : ∀ n, 0 < α n)
    (hμ : ∀ n i, 0 < μ n i)
    (hlim : ∀ i, Tendsto (fun n => μ n i * N n ^ (((d : ℝ) + 1) / d) / α n) atTop (𝓝 (c i)))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (M : ∀ n, ℕ → Ω n → Set (Torus (N n ^ ((1 : ℝ) / d)) d × ℝ))
    (hM : ∀ n, IsMutationModel (P n) (N n ^ ((1 : ℝ) / d)) d k (μ n) (M n))
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (M' : ℕ → Ω' → Set (Torus 1 d × ℝ)) (hM' : IsMutationModel P' 1 d k c M') :
    TendstoInDistribution
      (fun n ω => ENNReal.ofReal (α n / N n ^ ((1 : ℝ) / d)) *
        waitingTime (torusDist (N n ^ ((1 : ℝ) / d)) d) (α n) (fun i => M n i ω) k)
      atTop (fun ω => waitingTime (torusDist 1 d) 1 (fun i => M' i ω) k) P P'

/-- **Critical scaling limit of the waiting time for two mutations.** Let `d ≥ 1` and
`c_1, c_2 > 0`. For each `n`, let `N n > 0` be the volume of the torus of side `(N n)^{1/d}`, let
the speed `α n` and the rates `μ n 0`, `μ n 1` of the first and second mutation be positive, and
let `M n` be the model on that torus with these rates under a probability measure `P n`. Let
`M'` be the model on the unit torus with rates `c_1` and `c_2 c_1^{d+1}` under a probability
measure `P'`. Assume `N n → ∞`, `μ n 0 (N n)^{(d+1)/d} / α n → c_1` and
`μ n 1 (α n)^d / (N n μ n 0)^{d+1} → c_2`. Then the rescaled waiting times
`(α n / (N n)^{1/d}) σ_2` converge in distribution to the waiting time
`Z_{d,2}(c_1, c_2 c_1^{d+1})` of `M'` for speed `1`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Corollary 13 (Case 11 for two mutations). -/
public theorem_wanted tendstoInDistribution_waitingTime_two {d : ℕ} (hd : 1 ≤ d) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {N α : ℕ → ℝ} {μ : ℕ → Fin 2 → ℝ} (hN : ∀ n, 0 < N n)
    (hNtop : Tendsto N atTop atTop) (hα : ∀ n, 0 < α n) (hμ : ∀ n i, 0 < μ n i)
    (h₁ : Tendsto (fun n => μ n 0 * N n ^ (((d : ℝ) + 1) / d) / α n) atTop (𝓝 c₁))
    (h₂ : Tendsto (fun n => μ n 1 * α n ^ d / (N n * μ n 0) ^ (d + 1)) atTop (𝓝 c₂))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (M : ∀ n, ℕ → Ω n → Set (Torus (N n ^ ((1 : ℝ) / d)) d × ℝ))
    (hM : ∀ n, IsMutationModel (P n) (N n ^ ((1 : ℝ) / d)) d 2 (μ n) (M n))
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (M' : ℕ → Ω' → Set (Torus 1 d × ℝ))
    (hM' : IsMutationModel P' 1 d 2 ![c₁, c₂ * c₁ ^ (d + 1)] M') :
    TendstoInDistribution
      (fun n ω => ENNReal.ofReal (α n / N n ^ ((1 : ℝ) / d)) *
        waitingTime (torusDist (N n ^ ((1 : ℝ) / d)) d) (α n) (fun i => M n i ω) 2)
      atTop (fun ω => waitingTime (torusDist 1 d) 1 (fun i => M' i ω) 2) P P'

/-- **Stochastic bounds on the unit-torus waiting time.** Let `d ≥ 1`, `k ≥ 1` and
`c_1, …, c_k > 0`, let `M` be the model on the unit torus `Torus 1 d` with rates `c` under a
probability measure `P`, and let `Z = Z_{d,k}(c_1, …, c_k)` be its waiting time for `k`
mutations with speed `1`. Let `W_1, …, W_k` be independent measurable random variables under a
probability measure `P'`, with `W_i` exponential of rate `c_i`. Then for every `t ≥ 0`,

`P'(t < ∑ W_i) ≤ P(t < Z) ≤ P'(t < (k - 1) √d / 2 + ∑ W_i)`,

that is `∑ W_i ⪯ Z ⪯ (k - 1) √d / 2 + ∑ W_i` in the stochastic order.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Proposition 14, Equation (30). -/
public theorem_wanted waitingTime_stochastic_bounds {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : ℕ → Ω → Set (Torus 1 d × ℝ)) (hM : IsMutationModel P 1 d k c M)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (W : Fin k → Ω' → ℝ) (hWm : ∀ i, Measurable (W i)) (hW : iIndepFun W P')
    (hlaw : ∀ i, P'.map (W i) = expMeasure (c i)) (t : ℝ≥0) :
    P' {ω | (t : ℝ) < ∑ i, W i ω} ≤
        P {ω | (t : ℝ≥0∞) < waitingTime (torusDist 1 d) 1 (fun i => M i ω) k} ∧
      P {ω | (t : ℝ≥0∞) < waitingTime (torusDist 1 d) 1 (fun i => M i ω) k} ≤
        P' {ω | (t : ℝ) < ((k : ℝ) - 1) * √d / 2 + ∑ i, W i ω}

/-- **Small-time asymptotics of the unit-torus waiting time.** Let `d ≥ 1`, `k ≥ 1` and
`c_1, …, c_k > 0`, let `M` be the model on the unit torus `Torus 1 d` with rates `c` under a
probability measure `P`, and let `Z = Z_{d,k}(c_1, …, c_k)` be its waiting time for `k`
mutations with speed `1`. Let `γ_d` be the volume of the Euclidean unit ball of `ℝ^d`. Then, as
`t` tends to `0` with `t > 0`,

`t^{-((k-1)d+k)} P(Z ≤ t) → (d!)^{k-1} γ_d^{k-1} c_1 ⋯ c_k / ((k-1)d + k)!`.

Source: J. Foo, K. Leder, J. Schweinsberg, *Mutation timing in a spatial model of evolution*,
arXiv:2001.01175 (2020), Proposition 15, and Section 3 (the incidence rate near `0`). -/
public theorem_wanted tendsto_waitingTime_cdf_div_pow {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : ℕ → Ω → Set (Torus 1 d × ℝ))
    (hM : IsMutationModel P 1 d k c M) :
    Tendsto
      (fun t : ℝ =>
        (P {ω | waitingTime (torusDist 1 d) 1 (fun i => M i ω) k ≤ ENNReal.ofReal t}).toReal /
          t ^ ((k - 1) * d + k))
      (𝓝[>] 0)
      (𝓝 ((d.factorial : ℝ) ^ (k - 1) *
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal ^ (k - 1) *
          (∏ i, c i) / ((k - 1) * d + k).factorial))

end WantedExt.Biology.CancerGenomics.SpatialMutationWaitingTimesWanted
