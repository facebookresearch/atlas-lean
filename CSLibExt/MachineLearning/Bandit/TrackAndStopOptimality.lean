/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.TrackAndStopTail
public import MathlibExt.Probability.Statistics.Sequential.ExpectedLogStopping
import Mathlib.Tactic

/-!
# Expected stopping time for Bernoulli Track-and-Stop
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open MathlibExt.Probability.Statistics

namespace Cslib.MachineLearning.Bandit.TrackAndStop

open BernoulliIdentificationInstance

/-- **Optimal-allocation Bernoulli Track-and-Stop.** Consider $k\ge2$ Bernoulli arms with true
means in $(0,1)$ and a unique best arm. Use optimal-allocation direct tracking with square-root
forced exploration and the Chernoff rule with threshold $\log(2t(k-1)/\delta)$ at round $t$.
For every $0<\delta<1$, its stopping time $\tau_\delta$ is finite almost surely, has finite
expectation, and its probability of returning a suboptimal arm is at most $\delta$.
The ratio $\mathbb E_\mu[\tau_\delta]/\log(1/\delta)$ is bounded above for all sufficiently
small positive $\delta$, and its upper limit as $\delta\downarrow0$ is at most $T^*(\mu)$.
Here $T^*(\mu)$ is the reciprocal of the best achievable worst-alternative information rate.
The allocation is evaluated on empirical means; at a tie or boundary estimate its target is
the point mass on arm zero before the forced-exploration rule is applied.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory, PMLR 49:998–1027 (2016),
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Theorem 10 (PDF p. 10),
Proposition 13 (PDF pp. 11–12; only the almost-sure finiteness statement), and §5.2,
Theorem 14 (PDF p. 13), specialized to Bernoulli direct tracking with $r(t)=2(k-1)t$
and $\alpha=1$. -/
theorem optimalTracking_expected_sampleComplexity {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (μ : BernoulliIdentificationInstance k) :
    (∀ δ : ℝ, δ ∈ Set.Ioo 0 1 →
      (∀ᵐ ω ∂trajectoryLaw μ.bandit (optimalTrackingPolicy k), chernoffTime k δ ω < ⊤) ∧
      (∫⁻ ω, ENat.toENNReal (chernoffTime k δ ω) ∂trajectoryLaw μ.bandit (optimalTrackingPolicy k))
        < ⊤ ∧
      (trajectoryLaw μ.bandit (optimalTrackingPolicy k)).real
        {ω | ∃ a : Fin k, a ≠ μ.best ∧ chernoffRecommendation δ ω = some a} ≤ δ) ∧
    limsup (fun δ : ℝ =>
      (∫⁻ ω, ENat.toENNReal (chernoffTime k δ ω) ∂trajectoryLaw μ.bandit (optimalTrackingPolicy k)
        ).toReal / Real.log (1 / δ)) (𝓝[>] 0) ≤ μ.characteristicTime.toReal ∧
    IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (fun δ : ℝ =>
      (∫⁻ ω, ENat.toENNReal (chernoffTime k δ ω) ∂trajectoryLaw μ.bandit (optimalTrackingPolicy k)
        ).toReal / Real.log (1 / δ)) := by
  let P := trajectoryLaw μ.bandit (optimalTrackingPolicy k)
  let C : ℝ := 2 * ((k - 1 : ℕ) : ℝ)
  have hC : 0 < C := mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
  let I := μ.characteristicTime.toReal⁻¹
  let : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  have hI : 0 < I := inv_pos.mpr
    (ENNReal.toReal_pos μ.characteristicTime_pos.ne' μ.characteristicTime_ne_top)
  have hm (δ : ℝ) (_h₁ : 0 < δ) (_h₂ : δ < 1) : Measurable (chernoffTime k δ) :=
    measurable_chernoffTime δ
  have ht : ∀ r : ℝ, 0 < r → r < I → ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ Summable b ∧
      ∀ᶠ t : ℕ in atTop, ∀ δ : ℝ, δ ∈ Set.Ioo 0 1 → Real.log (C * t / δ) < (t : ℝ) * r →
        P.real {ω | (t : WithTop ℕ) < chernoffTime k δ ω} ≤ b t :=
    fun _ _ hr => optimalTracking_summable_stopTail μ hr
  refine ⟨?_, ?_, isBoundedUnder_lintegral_div_log_of_summable_tail (chernoffTime k) hC hI ht hm⟩
  · intro δ hδ
    exact ⟨ae_lt_top_of_summable_tail (chernoffTime k) hC hI ht hδ,
      lintegral_lt_top_of_summable_tail (chernoffTime k) hC hI ht hm hδ,
      chernoffRecommendation_error_le hk μ.bandit (optimalTrackingPolicy k) (fun _ => rfl)
        μ.interior μ.best μ.uniqueBest hδ⟩
  · have hlim := limsup_lintegral_div_log_le_of_summable_tail (chernoffTime k) hC hI ht hm
    simpa only [I, inv_inv] using hlim

end Cslib.MachineLearning.Bandit.TrackAndStop
