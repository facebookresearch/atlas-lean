/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.TrackAndStop
public import CSLibExt.MachineLearning.Bandit.TrackAndStopWindow
public import CSLibExt.MachineLearning.Bandit.TrackAndStopPlugin
public import CSLibExt.MachineLearning.Bandit.TrackAndStopDeviation
public import CSLibExt.MachineLearning.Bandit.TrackAndStopInformationGrowth
import Mathlib.Tactic

/-!
# Bernoulli histories and finite-window control of the Chernoff stopping rule
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

namespace Cslib.MachineLearning.Bandit.TrackAndStop

variable {k : ℕ}

private lemma ae_binary_trajectory (μ : BernoulliIdentificationInstance k) (π : Policy k) :
    ∀ᵐ ω ∂trajectoryLaw μ.bandit π, ∀ n, (ω n).2 ∈ ({0, 1} : Set ℝ) := by
  classical
  rw [ae_all_iff]
  intro n
  let g (ω : Trajectory k) := ((Trajectory.prefix n ω, (ω n).1), (ω n).2)
  have hg : Measurable g := ((Trajectory.measurable_prefix n).prodMk
    (measurable_pi_apply n).fst).prodMk (measurable_pi_apply n).snd
  have hmap : (trajectoryLaw μ.bandit π).map g =
      (canonicalLaw μ.bandit π n ⊗ₘ π.kernel n) ⊗ₘ μ.bandit.rewardKernel n := by
    let j := Fin.last n
    change _ = (canonicalLaw μ.bandit π j ⊗ₘ π.kernel j) ⊗ₘ μ.bandit.rewardKernel j
    rw [← map_take_action_reward_canonicalLaw μ.bandit π j,
      ← map_prefix_trajectoryLaw μ.bandit π (n + 1),
      Measure.map_map (History.measurable_take_action_reward j) (Trajectory.measurable_prefix _)]
    rfl
  have hs : MeasurableSet ({0, 1} : Set ℝ) :=
    (measurableSet_singleton (1 : ℝ)).insert 0
  have hz : ∀ᵐ z ∂((trajectoryLaw μ.bandit π).map g), z.2 ∈ ({0, 1} : Set ℝ) := by
    rw [hmap]
    apply Measure.ae_compProd_of_ae_ae (measurable_snd hs)
    filter_upwards with z
    rw [StochasticBandit.rewardKernel_apply]
    change ∀ᵐ x ∂bernoulliMeasure (1 : ℝ) 0 (μ.prob z.2), x ∈ ({0, 1} : Set ℝ)
    rw [ae_iff]
    apply bernoulliMeasure_apply_of_notMem_of_notMem
    · exact hs.compl
    · simp
    · simp
  exact ae_of_ae_map hg.aemeasurable hz

private lemma frequency_eq_estimate {t : ℕ} (h : History k t)
    (hh : ∀ j, (h j).2 ∈ ({0, 1} : Set ℝ))
    (a : Fin k) :
    (empiricalMean (successCount a h) (failCount a h) : ℝ) = empiricalArmMeans h a := by
  change (successCount a h : ℝ) / ((successCount a h : ℝ) + (failCount a h : ℝ)) =
    UCB.rewardSum a h / (pullCount a h : ℝ)
  rw [← Nat.cast_add, successCount_add_failCount]
  congr 1
  rw [successCount_eq_sum, UCB.rewardSum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  rcases Set.mem_insert_iff.mp (hh j) with hj | hj
  · simp [hj]
  · have hr : (h j).2 = 1 := hj
    simp [hr]

private lemma chernoffTime_le_of_pair_cross (δ : ℝ) {t : ℕ} (ht : 0 < t) (ω : Trajectory k)
    (a : Fin k) (hc : ∀ b ≠ a, bernoulliThreshold k t δ <
      pairStatistic (successCount a (Trajectory.prefix t ω)) (failCount a (Trajectory.prefix t ω))
        (successCount b (Trajectory.prefix t ω)) (failCount b (Trajectory.prefix t ω))) :
    chernoffTime k δ ω ≤ t := by
  apply hittingAfter_le_of_mem (n := 1) ht
  change (chernoffCandidate δ (Trajectory.prefix t ω)).isSome = true
  classical
  unfold chernoffCandidate chooseCounts
  split
  · rfl
  · rename_i hn
    exact (hn ⟨a, hc⟩).elim

/-- **Measurability of the Bernoulli Chernoff time.** For a real threshold parameter, the
first strict crossing time of the Bernoulli Chernoff rule, with value infinity if it never
crosses, is measurable as a function of the full arm–reward trajectory.

Source: Garivier and Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory, PMLR 49:998–1027 (2016),
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §3.2, (8) (PDF p. 8);
the source does not state this measurability assertion separately. -/
theorem measurable_chernoffTime (δ : ℝ) : Measurable (chernoffTime k δ) := by
  classical
  apply measurable_to_countable'
  intro x
  cases x using WithTop.recTopCoe with
  | top =>
    have heq : (chernoffTime k δ) ⁻¹' {⊤} =
        (⋃ n : ℕ, {ω | chernoffTime k δ ω ≤ ↑n})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, not_exists, not_le]
      cases chernoffTime k δ ω using WithTop.recTopCoe with
      | top => simp
      | coe j => simp only [WithTop.coe_ne_top, false_iff, not_forall, not_lt];
                 exact ⟨j, le_rfl⟩
    rw [heq]
    exact (MeasurableSet.iUnion fun n => (observationFiltration k).le n _
      ((isStoppingTime_chernoffTime (k := k) δ) n)).compl
  | coe n =>
    exact (observationFiltration k).le n _
      ((isStoppingTime_chernoffTime (k := k) δ).measurableSet_eq n)


private lemma target_near {W : (Fin k → ℝ) → PMF (Fin k)} {m : Fin k → ℝ}
    (hW : ∀ a, ContinuousAt (fun x => (W x a).toReal) m) {η : ℝ} (hη : 0 < η) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ x : Fin k → ℝ, (∀ i, |x i - m i| < ζ) →
      ∀ i, (W x i).toReal ≤ (W m i).toReal + η := by
  have hall : ∀ᶠ x in 𝓝 m, ∀ a, (W x a).toReal < (W m a).toReal + η := by
    refine eventually_all.2 fun a => ?_
    exact (hW a).tendsto.eventually_lt_const (by linarith)
  obtain ⟨ζ, hζ, hz⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨ζ, hζ, fun x hx a => (hz ?_ a).le⟩
  exact (dist_pi_lt_iff hζ).mpr fun i => by simpa only [Real.dist_eq] using hx i

private theorem tail_of_local_growth [NeZero k] (μ : BernoulliIdentificationInstance k)
    (W : (Fin k → ℝ) → PMF (Fin k)) (hm : ∀ a, Measurable fun x => (W x a).toReal)
    (hc : ∀ a, ContinuousAt (fun x => (W x a).toReal) (fun a => (μ.prob a : ℝ)))
    {r : ℝ} {ε : ℝ} (hε : 0 < ε)
    (hg : ∀ (t : ℕ) (s f : Fin k → ℕ), 0 < t → (∑ i, (s i + f i)) = t →
      (∀ i, |(empiricalMean (s i) (f i) : ℝ) - μ.prob i| < ε) →
      (∀ i, |((s i + f i : ℕ) : ℝ) / t - (W (fun a => (μ.prob a : ℝ)) i).toReal| < ε) →
      ∀ b ≠ μ.best, (t : ℝ) * r < pairStatistic (s μ.best) (f μ.best) (s b) (f b))
    (hs : ∀ η ξ : ℝ, 0 < η → 0 < ξ → Summable (fun t : ℕ =>
      (trajectoryLaw μ.bandit (dTrackingPolicy (fun _ h => W (empiricalArmMeans h))
        (fun n a => (hm a).comp (measurable_empiricalArmMeans n)))).real
        {ω | ∃ s : ℕ, η * t ≤ s ∧ s ≤ t ∧ ∃ a : Fin k,
          ξ ≤ |empiricalArmMeans (Trajectory.prefix s ω) a - (μ.prob a : ℝ)|})) :
    ∃ b : ℕ → ℝ, (∀ t, 0 ≤ b t) ∧ Summable b ∧ ∀ᶠ t : ℕ in atTop, ∀ δ : ℝ,
      δ ∈ Set.Ioo 0 1 → bernoulliThreshold k t δ < (t : ℝ) * r →
      (trajectoryLaw μ.bandit (dTrackingPolicy (fun _ h => W (empiricalArmMeans h))
        (fun n a => (hm a).comp (measurable_empiricalArmMeans n)))).real
        {ω | (t : WithTop ℕ) < chernoffTime k δ ω} ≤ b t := by
  classical
  let v := W (fun a => (μ.prob a : ℝ))
  let w (n : ℕ) (h : History k n) := W (empiricalArmMeans h)
  have hw (n : ℕ) (a : Fin k) : Measurable (fun h => (w n h a).toReal) :=
    (hm a).comp (measurable_empiricalArmMeans n)
  let P := trajectoryLaw μ.bandit (dTrackingPolicy w hw)
  obtain ⟨η, hη, hη1, htrack⟩ := ae_dTracking_window μ.bandit w hw v hε
  obtain ⟨ζ, hζ, hnear⟩ := target_near hc hη
  let ξ := min ζ ε
  have hξ : 0 < ξ := lt_min hζ hε
  let B (t : ℕ) : Set (Trajectory k) := {ω | ∃ s : ℕ, η * t ≤ s ∧ s ≤ t ∧ ∃ a : Fin k,
    ξ ≤ |empiricalArmMeans (Trajectory.prefix s ω) a - (μ.prob a : ℝ)|}
  refine ⟨fun t => P.real (B t), fun _ => ENNReal.toReal_nonneg, hs η ξ hη hξ, ?_⟩
  filter_upwards [htrack, eventually_gt_atTop (0 : ℕ)] with t htr ht
  intro δ _ hβ
  apply ENNReal.toReal_mono (measure_ne_top P (B t)) (measure_mono_ae ?_)
  filter_upwards [htr, ae_binary_trajectory μ (dTrackingPolicy w hw)] with ω hpr hb
  intro hn
  by_contra hbad
  have hgood (s : ℕ) (h₁ : η * t ≤ s) (h₂ : s ≤ t) (i : Fin k) :
      |empiricalArmMeans (Trajectory.prefix s ω) i - (μ.prob i : ℝ)| < ξ :=
    lt_of_not_ge fun hu => hbad ⟨s, h₁, h₂, i, hu⟩
  have hat : η * t ≤ t := by
    simpa using mul_le_mul_of_nonneg_right hη1 (Nat.cast_nonneg (α := ℝ) t)
  let h := Trajectory.prefix t ω
  let sc i := successCount i h
  let fc i := failCount i h
  have htot i : sc i + fc i = pullCount i h := successCount_add_failCount i h
  have hfreq i : (empiricalMean (sc i) (fc i) : ℝ) = empiricalArmMeans h i :=
    frequency_eq_estimate h (fun j => hb j) i
  have hprop := hpr fun s hs₁ hs₂ => hnear (empiricalArmMeans (Trajectory.prefix s ω))
    (fun i => (hgood s hs₁ hs₂ i).trans_le (min_le_left _ _))
  have hscore := hg t sc fc ht (by simpa only [htot] using sum_pullCount h)
    (fun i => by rw [hfreq]; exact (hgood t hat le_rfl i).trans_le (min_le_right _ _))
    (fun i => by rw [htot]; exact hprop i)
  exact (not_lt_of_ge (chernoffTime_le_of_pair_cross δ ht ω μ.best
    (fun a ha => hβ.trans (hscore a ha)))) hn


open BernoulliIdentificationInstance

/-- **Summable late-stopping tails at every subcritical rate.** Run optimal-allocation direct
tracking in an interior Bernoulli instance $\mu$ with $k>0$ arms and a unique best arm. Write
$T^*(\mu)$ for its identification characteristic time. For each real $r<1/T^*(\mu)$ there is
one summable nonnegative sequence $b_t$ such that, for all sufficiently large $t$, uniformly
over $0<\delta<1$ with $\log(2t(k-1)/\delta)<tr$, the probability that the Chernoff stopping
time at risk $\delta$ exceeds $t$ is at most $b_t$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory, PMLR 49:998–1027 (2016),
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), Appendix D.1, Lemmas 19–20
(PDF p. 28) and the bound on late stopping (PDF p. 29); the source uses a different time window. -/
theorem optimalTracking_summable_stopTail [NeZero k] (μ : BernoulliIdentificationInstance k)
    {r : ℝ} (hr : r < μ.characteristicTime.toReal⁻¹) :
    ∃ b : ℕ → ℝ, (∀ t, 0 ≤ b t) ∧ Summable b ∧ ∀ᶠ t : ℕ in atTop, ∀ δ : ℝ,
      δ ∈ Set.Ioo 0 1 → bernoulliThreshold k t δ < (t : ℝ) * r →
      (trajectoryLaw μ.bandit (optimalTrackingPolicy k)).real
        {ω | (t : WithTop ℕ) < chernoffTime k δ ω} ≤ b t := by
  let W := completeAllocation (optimalAllocation (k := k))
  let hm := measurable_completeAllocation (optimalAllocation (k := k))
    tendsto_toReal_optimalAllocation
  obtain ⟨ε, hε, hgood⟩ := exists_pos_lt_pairStatistic_optimalAllocation μ hr
  have hv : W (fun a => (μ.prob a : ℝ)) = μ.optimalAllocation := by
    have e : (fun a => (μ.prob a : ℝ)) = μ.bandit.mean := funext fun a => (μ.mean_bandit a).symm
    rw [e]; exact completeAllocation_mean _ _
  refine tail_of_local_growth μ W hm (μ.continuousAt_completeAllocation_optimalAllocation)
    hε (fun t s f _ _ he hp => hgood s f t he (by simpa only [hv] using hp)) ?_
  intro η ξ hη hξ
  exact summable_dTracking_badEstimateWindow μ (fun _ h => W (empiricalArmMeans h))
    (fun n a => (hm a).comp (measurable_empiricalArmMeans n)) hη hξ

end Cslib.MachineLearning.Bandit.TrackAndStop
