/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.IdentificationCharacteristicTime
public import CSLibExt.MachineLearning.Bandit.TrackAndStopEstimates
public import CSLibExt.MachineLearning.UCB.RegretBound
public import Mathlib.Analysis.PSeries
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Deviations of the empirical means under direct tracking

Run the direct-tracking policy with square-root forced exploration, and any measurable target
allocations, on a Bernoulli identification instance with $k > 0$ arms and success probabilities
$p_a$. For $\eta \in \mathbb R$ and $\xi \ge 0$, the probability that some round $s$ with
$\eta t \le s \le t$ has an arm $a$ whose empirical mean after $s$ rounds is at distance at
least $\xi$ from $p_a$ is at most $2k(t + 1)^2 e^{-2\xi^2(\sqrt{\eta t} - k/2 - 1)}$, and for
$\eta > 0$ and $\xi > 0$ these probabilities are summable in $t$.

## Main results

* `dTracking_real_badEstimateWindow_le`: the bound on a window of rounds.
* `summable_dTracking_badEstimateWindow`: the summability of the window probabilities.

## References

* A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
  29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027 (2016), Appendix D.1,
  Lemma 19 (PDF p. 28), and Appendix D.2 (PDF p. 30),
  [publisher copy](https://proceedings.mlr.press/v49/garivier16a.pdf).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ}

section Stack

/- Hoeffding's bound on a reward stack. Let $\nu$ be a $k$-armed bandit whose centred rewards
$r \mapsto r - \mu_i$ have sub-Gaussian moment-generating functions with parameter $c > 0$ under
their laws, let $\xi \ge 0$ and $j \in \mathbb N$. Under the law of the reward stacks (independent
rewards $x_{m,i}$ with law $\nu_i$), the mean of the first $j$ rewards of arm $a$ is at distance
at least $\xi$ from $\mu_a$ with probability at most $2 e^{-j \xi^2 / (2c)}$. For $j = 0$ the
empty mean is $0$ and the bound is $2$. -/
private theorem stackLaw_real_le_abs_empMean_sub_le {ν : StochasticBandit k} {c : ℝ≥0}
    (hc : 0 < c)
    (hν : ∀ i, HasSubgaussianMGF (fun r ↦ r - ν.mean i) c (ν.law i)) (a : Fin k) {ξ : ℝ}
    (hξ : 0 ≤ ξ) (j : ℕ) :
    (UCB.stackLaw ν).real {x | ξ ≤ |UCB.empMean (fun m ↦ x m a) j - ν.mean a|} ≤
      2 * exp (-(j * (ξ ^ 2 / (2 * c)))) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [Nat.cast_zero, zero_mul, neg_zero, exp_zero, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  have hj1 : 1 ≤ j := hj
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hexp : -((j : ℝ) * ξ) ^ 2 / (2 * j * (c : ℝ)) = -(j * (ξ ^ 2 / (2 * c))) := by
    rw [div_eq_iff (by positivity)]
    field_simp
  have hup : (UCB.stackLaw ν).real {x | ν.mean a + ξ ≤ UCB.empMean (fun m ↦ x m a) j} ≤
      exp (-(j * (ξ ^ 2 / (2 * c)))) := by
    have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
      (UCB.iIndepFun_entry_sub ν a (ν.mean a)) (n := j)
      (fun m _ ↦ UCB.hasSubgaussianMGF_entry_sub hν m a) (ε := j * ξ) (mul_nonneg hjR.le hξ)
    rw [← UCB.setOf_le_empMean_eq a _ _ hj1, hexp] at h
    exact h
  have hlow : (UCB.stackLaw ν).real {x | UCB.empMean (fun m ↦ x m a) j ≤ ν.mean a - ξ} ≤
      exp (-(j * (ξ ^ 2 / (2 * c)))) := by
    have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
      (UCB.iIndepFun_sub_entry ν a (ν.mean a)) (n := j)
      (fun m _ ↦ UCB.hasSubgaussianMGF_sub_entry hν m a) (ε := j * ξ) (mul_nonneg hjR.le hξ)
    rw [← UCB.setOf_empMean_le_eq a _ _ hj1, hexp] at h
    exact h
  have hsub : {x : ℕ → Fin k → ℝ | ξ ≤ |UCB.empMean (fun m ↦ x m a) j - ν.mean a|} ⊆
      {x | ν.mean a + ξ ≤ UCB.empMean (fun m ↦ x m a) j} ∪
        {x | UCB.empMean (fun m ↦ x m a) j ≤ ν.mean a - ξ} := by
    intro x hx
    have hx' : ξ ≤ |UCB.empMean (fun m ↦ x m a) j - ν.mean a| := hx
    by_cases h1 : ν.mean a + ξ ≤ UCB.empMean (fun m ↦ x m a) j
    · exact Or.inl h1
    · refine Or.inr ?_
      change UCB.empMean (fun m ↦ x m a) j ≤ ν.mean a - ξ
      by_contra h2
      have : |UCB.empMean (fun m ↦ x m a) j - ν.mean a| < ξ :=
        abs_lt.2 ⟨by linarith, by linarith⟩
      linarith
  calc (UCB.stackLaw ν).real {x | ξ ≤ |UCB.empMean (fun m ↦ x m a) j - ν.mean a|}
      ≤ (UCB.stackLaw ν).real ({x | ν.mean a + ξ ≤ UCB.empMean (fun m ↦ x m a) j} ∪
          {x | UCB.empMean (fun m ↦ x m a) j ≤ ν.mean a - ξ}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ exp (-(j * (ξ ^ 2 / (2 * c)))) + exp (-(j * (ξ ^ 2 / (2 * c)))) := add_le_add hup hlow
    _ = 2 * exp (-(j * (ξ ^ 2 / (2 * c)))) := by ring

/- Hoeffding's lemma for an interior Bernoulli arm. For a Bernoulli identification instance,
the centred reward of each arm has a sub-Gaussian moment-generating function with parameter
$1/4$, written $(\lVert 1 - 0 \rVert / 2)^2$. -/
private theorem BernoulliIdentificationInstance.hasSubgaussianMGF_bandit
    (μ : BernoulliIdentificationInstance k) (a : Fin k) :
    HasSubgaussianMGF (fun r ↦ r - μ.bandit.mean a) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2)
      (μ.bandit.law a) := by
  have hb : ∀ᵐ r ∂(μ.bandit.law a), id r ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    change bernoulliMeasure (1 : ℝ) 0 (μ.prob a) {r | ¬ id r ∈ Set.Icc (0 : ℝ) 1} = 0
    exact bernoulliMeasure_apply_of_notMem_of_notMem _ measurableSet_Icc.compl
      (by simp) (by simp)
  exact hasSubgaussianMGF_of_mem_Icc (X := id) measurable_id.aemeasurable hb

end Stack

section Tracking

private lemma empiricalArmMeans_detRun (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ)
    (n : ℕ) (a : Fin k) :
    empiricalArmMeans (detRun f x n) a =
      UCB.empMean (fun i ↦ x i a) (pullCount a (detRun f x n)) := by
  rw [empiricalArmMeans, UCB.empMean, UCB.rewardSum_detRun]

variable [NeZero k]

/- Direct tracking from the reward stacks. For any stochastic bandit and measurable target
allocations, the canonical law of $n$ rounds of the direct-tracking policy is the image of the law
of the reward stacks under the deterministic run of the direct-tracking rule. -/
private theorem canonicalLaw_dTracking_eq_map (ν : StochasticBandit k)
    (w : ∀ n, History k n → PMF (Fin k)) (hw : ∀ n a, Measurable fun h ↦ (w n h a).toReal)
    (n : ℕ) :
    canonicalLaw ν (dTrackingPolicy w hw) n = (UCB.stackLaw ν).map fun x ↦
      detRun (fun t h ↦ dTrackingArm t (fun a ↦ pullCount a h) (w t h)) x n := by
  rw [← map_snd_rewardStackLaw ν (dTrackingPolicy w hw),
    rewardStackLaw_eq_map_detRun ν (dTrackingPolicy w hw) (measurable_dTrackingArm w hw)
      (fun _ ↦ rfl) n]
  exact Measure.map_map measurable_snd
    (measurable_id.prodMk (measurable_detRun (measurable_dTrackingArm w hw) n))

/- Deviation of one empirical mean under direct tracking, for $c$-sub-Gaussian centred rewards:
at most $2(s + 1)\exp(-(\sqrt s - k/2 - 1)\,\xi^2 / (2c))$ after $s$ rounds. -/
private theorem dTracking_real_le_abs_empiricalArmMeans_sub_le (ν : StochasticBandit k)
    {c : ℝ≥0} (hc : 0 < c) (hν : ∀ i, HasSubgaussianMGF (fun r ↦ r - ν.mean i) c (ν.law i))
    (w : ∀ n, History k n → PMF (Fin k)) (hw : ∀ n a, Measurable fun h ↦ (w n h a).toReal)
    (a : Fin k) {ξ : ℝ} (hξ : 0 ≤ ξ) (s : ℕ) :
    (trajectoryLaw ν (dTrackingPolicy w hw)).real
        {ω | ξ ≤ |empiricalArmMeans (Trajectory.prefix s ω) a - ν.mean a|} ≤
      2 * (s + 1) * exp (-((Real.sqrt s - k / 2 - 1) * (ξ ^ 2 / (2 * c)))) := by
  set P := trajectoryLaw ν (dTrackingPolicy w hw)
  set ρ : ℝ := ξ ^ 2 / (2 * c)
  have hρ : 0 ≤ ρ := by positivity
  set y : ℝ := Real.sqrt s - k / 2 - 1
  set E : Set (History k s) := {h | ξ ≤ |empiricalArmMeans h a - ν.mean a|}
  have hE : MeasurableSet E := measurableSet_le measurable_const
    (continuous_abs.measurable.comp
      (((measurable_pi_apply a).comp (measurable_empiricalArmMeans s)).sub_const _))
  set F : Set (History k s) := ⋂ b, {h | y ≤ (pullCount b h : ℝ)}
  have hF : MeasurableSet F := MeasurableSet.iInter fun b ↦ measurableSet_le measurable_const
    ((measurable_of_countable fun j : ℕ ↦ (j : ℝ)).comp (measurable_pullCount b))
  have hlaw : P.map (Trajectory.prefix s) = canonicalLaw ν (dTrackingPolicy w hw) s :=
    map_prefix_trajectoryLaw ν _ s
  -- The forced-exploration floor holds almost surely.
  have hFc : (canonicalLaw ν (dTrackingPolicy w hw) s).real Fᶜ = 0 := by
    have hae := ae_dTracking_sqrt_le_pullCount ν w hw
    have hae' : ∀ᵐ h ∂(canonicalLaw ν (dTrackingPolicy w hw) s), h ∈ F := by
      rw [← hlaw, ae_map_iff (Trajectory.measurable_prefix s).aemeasurable (p := fun h ↦ h ∈ F)
        hF]
      filter_upwards [hae] with ω hω
      exact Set.mem_iInter.2 fun b ↦ hω s b
    have h0 : (canonicalLaw ν (dTrackingPolicy w hw) s) Fᶜ = 0 := ae_iff.1 hae'
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  -- The deviation event at round `s` is contained in a union of stack events.
  set m : ℕ := ⌈y⌉₊
  have hsub : (fun x ↦ detRun (fun t h ↦ dTrackingArm t (fun a ↦ pullCount a h) (w t h)) x s) ⁻¹'
      (E ∩ F) ⊆ ⋃ j ∈ Icc m s, {x | ξ ≤ |UCB.empMean (fun i ↦ x i a) j - ν.mean a|} := by
    rintro x ⟨hxE, hxF⟩
    have hN : y ≤ (pullCount a
        (detRun (fun t h ↦ dTrackingArm t (fun a ↦ pullCount a h) (w t h)) x s) : ℝ) :=
      Set.mem_iInter.1 hxF a
    refine Set.mem_iUnion₂.2 ⟨_, Finset.mem_Icc.2 ⟨Nat.ceil_le.2 hN, pullCount_le a _⟩, ?_⟩
    have hxE' : ξ ≤ |empiricalArmMeans
        (detRun (fun t h ↦ dTrackingArm t (fun a ↦ pullCount a h) (w t h)) x s) a - ν.mean a| :=
      hxE
    rw [empiricalArmMeans_detRun] at hxE'
    exact hxE'
  -- Each stack event is bounded by the floor exponent.
  have hterm : ∀ j ∈ Icc m s,
      (UCB.stackLaw ν).real {x | ξ ≤ |UCB.empMean (fun i ↦ x i a) j - ν.mean a|} ≤
        2 * exp (-(y * ρ)) := by
    intro j hj
    have hmj : (m : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.1 hj).1
    have hyj : y ≤ j := (Nat.le_ceil y).trans hmj
    refine (stackLaw_real_le_abs_empMean_sub_le hc hν a hξ j).trans ?_
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hyj hρ))) (by norm_num)
  have hcard : ((Icc m s).card : ℝ) ≤ s + 1 := by
    rw [Nat.card_Icc]
    exact_mod_cast Nat.sub_le _ _
  calc P.real {ω | ξ ≤ |empiricalArmMeans (Trajectory.prefix s ω) a - ν.mean a|}
      = (canonicalLaw ν (dTrackingPolicy w hw) s).real E := by
        rw [← hlaw, map_measureReal_apply (Trajectory.measurable_prefix s) hE]
        rfl
    _ ≤ (canonicalLaw ν (dTrackingPolicy w hw) s).real ((E ∩ F) ∪ Fᶜ) := by
        refine measureReal_mono (fun h hh ↦ ?_) (measure_ne_top _ _)
        by_cases hhF : h ∈ F
        · exact Or.inl ⟨hh, hhF⟩
        · exact Or.inr hhF
    _ ≤ (canonicalLaw ν (dTrackingPolicy w hw) s).real (E ∩ F) +
          (canonicalLaw ν (dTrackingPolicy w hw) s).real Fᶜ := measureReal_union_le _ _
    _ = (UCB.stackLaw ν).real ((fun x ↦
          detRun (fun t h ↦ dTrackingArm t (fun a ↦ pullCount a h) (w t h)) x s) ⁻¹' (E ∩ F)) := by
        rw [hFc, add_zero, canonicalLaw_dTracking_eq_map ν w hw s,
          map_measureReal_apply (measurable_detRun (measurable_dTrackingArm w hw) s)
            (hE.inter hF)]
    _ ≤ (UCB.stackLaw ν).real
          (⋃ j ∈ Icc m s, {x | ξ ≤ |UCB.empMean (fun i ↦ x i a) j - ν.mean a|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ j ∈ Icc m s,
          (UCB.stackLaw ν).real {x | ξ ≤ |UCB.empMean (fun i ↦ x i a) j - ν.mean a|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ Icc m s, 2 * exp (-(y * ρ)) := Finset.sum_le_sum hterm
    _ = (Icc m s).card * (2 * exp (-(y * ρ))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (s + 1) * (2 * exp (-(y * ρ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * (s + 1) * exp (-(y * ρ)) := by ring

/- The window bound for $c$-sub-Gaussian centred rewards. -/
private theorem dTracking_real_badEstimateWindow_le_of_subgaussian (ν : StochasticBandit k)
    {c : ℝ≥0} (hc : 0 < c)
    (hν : ∀ i, HasSubgaussianMGF (fun r ↦ r - ν.mean i) c (ν.law i))
    (w : ∀ n, History k n → PMF (Fin k)) (hw : ∀ n a, Measurable fun h ↦ (w n h a).toReal)
    (η : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (t : ℕ) :
    (trajectoryLaw ν (dTrackingPolicy w hw)).real {ω | ∃ s : ℕ, η * (t : ℝ) ≤ s ∧ s ≤ t ∧
        ∃ a : Fin k, ξ ≤ |empiricalArmMeans (Trajectory.prefix s ω) a - ν.mean a|} ≤
      2 * k * ((t : ℝ) + 1) ^ 2 *
        exp (-((Real.sqrt (η * t) - k / 2 - 1) * (ξ ^ 2 / (2 * c)))) := by
  set P := trajectoryLaw ν (dTrackingPolicy w hw)
  set ρ : ℝ := ξ ^ 2 / (2 * c)
  have hρ : 0 ≤ ρ := by positivity
  set B : ℝ := 2 * ((t : ℝ) + 1) * exp (-((Real.sqrt (η * t) - k / 2 - 1) * ρ)) with hB
  set S := (range (t + 1)).filter fun s : ℕ ↦ η * (t : ℝ) ≤ s
  have hsub : {ω : Trajectory k | ∃ s : ℕ, η * (t : ℝ) ≤ s ∧ s ≤ t ∧
      ∃ a : Fin k, ξ ≤ |empiricalArmMeans (Trajectory.prefix s ω) a - ν.mean a|} ⊆
      ⋃ s ∈ S, ⋃ a ∈ (univ : Finset (Fin k)),
        {ω | ξ ≤ |empiricalArmMeans (Trajectory.prefix s ω) a - ν.mean a|} := by
    rintro ω ⟨s, hst, hs, a, ha⟩
    exact Set.mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hs),
      hst⟩, Set.mem_iUnion₂.2 ⟨a, Finset.mem_univ a, ha⟩⟩
  have hterm : ∀ s ∈ S, ∀ a ∈ (univ : Finset (Fin k)),
      P.real {ω | ξ ≤ |empiricalArmMeans (Trajectory.prefix s ω) a - ν.mean a|} ≤ B := by
    intro s hs a _
    have hs' := Finset.mem_filter.1 hs
    have hst : s ≤ t := Nat.le_of_lt_succ (Finset.mem_range.1 hs'.1)
    have hsR : (s : ℝ) ≤ t := by exact_mod_cast hst
    have hsq : Real.sqrt (η * t) ≤ Real.sqrt s := Real.sqrt_le_sqrt hs'.2
    refine (dTracking_real_le_abs_empiricalArmMeans_sub_le ν hc hν w hw a hξ s).trans ?_
    have h1 : exp (-((Real.sqrt s - k / 2 - 1) * ρ)) ≤
        exp (-((Real.sqrt (η * t) - k / 2 - 1) * ρ)) :=
      exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hρ))
    have h2 : (2 : ℝ) * (s + 1) ≤ 2 * (t + 1) := by linarith
    exact mul_le_mul h2 h1 (exp_pos _).le (by positivity)
  have hcard : (S.card : ℝ) ≤ t + 1 := by
    have : S.card ≤ t + 1 := (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  calc P.real {ω | ∃ s : ℕ, η * (t : ℝ) ≤ s ∧ s ≤ t ∧
        ∃ a : Fin k, ξ ≤ |empiricalArmMeans (Trajectory.prefix s ω) a - ν.mean a|}
      ≤ P.real (⋃ s ∈ S, ⋃ a ∈ (univ : Finset (Fin k)),
          {ω | ξ ≤ |empiricalArmMeans (Trajectory.prefix s ω) a - ν.mean a|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ s ∈ S, P.real (⋃ a ∈ (univ : Finset (Fin k)),
          {ω | ξ ≤ |empiricalArmMeans (Trajectory.prefix s ω) a - ν.mean a|}) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ s ∈ S, ∑ a ∈ (univ : Finset (Fin k)),
          P.real {ω | ξ ≤ |empiricalArmMeans (Trajectory.prefix s ω) a - ν.mean a|} :=
        Finset.sum_le_sum fun s _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _s ∈ S, ∑ _a ∈ (univ : Finset (Fin k)), B :=
        Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun a ha ↦ hterm s hs a ha
    _ = S.card * (k * B) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          nsmul_eq_mul]
    _ ≤ (t + 1) * (k * B) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * k * ((t : ℝ) + 1) ^ 2 * exp (-((Real.sqrt (η * t) - k / 2 - 1) * ρ)) := by
        rw [hB]; ring

end Tracking

section Summable

/- Summability of a stretched exponential. For $\rho > 0$ and $\eta > 0$, the series
$\sum_t (t + 1)^2 e^{-\rho\sqrt{\eta t}}$ converges. -/
private theorem summable_sq_mul_exp_neg_sqrt {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) :
    Summable fun t : ℕ ↦ ((t : ℝ) + 1) ^ 2 * exp (-(ρ * Real.sqrt (η * t))) := by
  have hC : 0 < 4 * (Nat.factorial 8 : ℝ) / (ρ ^ 8 * η ^ 4) := by positivity
  have key : ∀ T : ℝ, 1 ≤ T → (T + 1) ^ 2 * exp (-(ρ * Real.sqrt (η * T))) ≤
      4 * (Nat.factorial 8 : ℝ) / (ρ ^ 8 * η ^ 4) * (1 / T ^ 2) := by
    intro T hT1
    have hT0 : 0 < T := by linarith
    have hηT : 0 ≤ η * T := mul_nonneg hη.le hT0.le
    have hz : 0 ≤ ρ * Real.sqrt (η * T) := mul_nonneg hρ.le (Real.sqrt_nonneg _)
    have hz8 : (ρ * Real.sqrt (η * T)) ^ 8 = ρ ^ 8 * (η ^ 4 * T ^ 4) := by
      have hs := Real.sq_sqrt hηT
      calc (ρ * Real.sqrt (η * T)) ^ 8 = ρ ^ 8 * (Real.sqrt (η * T) ^ 2) ^ 4 := by ring
        _ = ρ ^ 8 * (η ^ 4 * T ^ 4) := by rw [hs]; ring
    have hexp := Real.pow_div_factorial_le_exp (ρ * Real.sqrt (η * T)) hz 8
    rw [hz8] at hexp
    have heq : 4 * (Nat.factorial 8 : ℝ) / (ρ ^ 8 * η ^ 4) *
        (ρ ^ 8 * (η ^ 4 * T ^ 4) / (Nat.factorial 8 : ℝ)) = 4 * T ^ 4 := by
      rw [div_mul_div_comm, div_eq_iff (by positivity)]
      ring
    have hlow : 4 * T ^ 4 ≤ 4 * (Nat.factorial 8 : ℝ) / (ρ ^ 8 * η ^ 4) *
        exp (ρ * Real.sqrt (η * T)) := by
      rw [← heq]
      exact mul_le_mul_of_nonneg_left hexp hC.le
    have hprod : 0 ≤ T ^ 2 * ((T - 1) * (3 * T + 1)) :=
      mul_nonneg (sq_nonneg T) (mul_nonneg (by linarith) (by linarith))
    have hsq : (T + 1) ^ 2 * T ^ 2 ≤ 4 * T ^ 4 := by nlinarith [hprod]
    rw [Real.exp_neg, mul_one_div, le_div_iff₀ (pow_pos hT0 2), mul_comm ((T + 1) ^ 2) _,
      mul_assoc, inv_mul_le_iff₀ (exp_pos _)]
    linarith [hsq, hlow, mul_comm (4 * (Nat.factorial 8 : ℝ) / (ρ ^ 8 * η ^ 4))
      (exp (ρ * Real.sqrt (η * T)))]
  rw [← summable_nat_add_iff 1]
  have hbase : Summable fun n : ℕ ↦
      4 * (Nat.factorial 8 : ℝ) / (ρ ^ 8 * η ^ 4) * (1 / ((n : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine (h.mul_left (4 * (Nat.factorial 8 : ℝ) / (ρ ^ 8 * η ^ 4))).congr fun n ↦ ?_
    simp only [Nat.cast_add, Nat.cast_one]
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) (exp_pos _).le)
    (fun n ↦ ?_) hbase
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  simpa only [Nat.cast_add, Nat.cast_one] using key ((n : ℝ) + 1) hn

variable [NeZero k]

/-- **Deviation of the empirical means on a window of rounds under direct tracking.** Let $\mu$
be a Bernoulli identification instance on $k > 0$ arms, with success probabilities
$p_a \in (0, 1)$ (reward $1$ with probability $p_a$, reward $0$ otherwise), and run the
direct-tracking policy with square-root forced exploration and any measurable target
allocations $w$. For the empirical mean $\hat\mu_a(s)$ of arm $a$ after $s$ rounds (the sum of
its rewards divided by its pull count, which is $0$ when the arm was not pulled), every
$\eta \in \mathbb R$, $\xi \ge 0$ and $t \in \mathbb N$:

$$\mathbb P\bigl(\exists s,\ \eta t \le s \le t,\ \exists a,\
|\hat\mu_a(s) - p_a| \ge \xi\bigr) \le
2k(t + 1)^2 \exp\bigl(-2\xi^2(\sqrt{\eta t} - k/2 - 1)\bigr).$$

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027 (2016), Appendix D.1,
Lemma 19 (PDF p. 28), and its proof in Appendix D.2 (PDF p. 30),
[publisher copy](https://proceedings.mlr.press/v49/garivier16a.pdf) (states
$\mathbb P(\mathcal E_T^c) \le B T \exp(-C T^{1/8})$ for the window $T^{1/4} \le t \le T$, with
constants $B$, $C$ depending on the instance); the source does not state this window or these
constants. -/
theorem dTracking_real_badEstimateWindow_le (μ : BernoulliIdentificationInstance k)
    (w : ∀ n, History k n → PMF (Fin k)) (hw : ∀ n a, Measurable fun h ↦ (w n h a).toReal)
    (η : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (t : ℕ) :
    (trajectoryLaw μ.bandit (dTrackingPolicy w hw)).real
        {ω | ∃ s : ℕ, η * (t : ℝ) ≤ s ∧ s ≤ t ∧
          ∃ a : Fin k, ξ ≤ |empiricalArmMeans (Trajectory.prefix s ω) a - (μ.prob a : ℝ)|} ≤
      2 * k * ((t : ℝ) + 1) ^ 2 * exp (-(2 * ξ ^ 2 * (Real.sqrt (η * t) - k / 2 - 1))) := by
  have hc : (0 : ℝ≥0) < (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 := by
    simp only [sub_zero, nnNorm_one]
    positivity
  have hle := dTracking_real_badEstimateWindow_le_of_subgaussian μ.bandit hc
    μ.hasSubgaussianMGF_bandit w hw η hξ t
  simp only [BernoulliIdentificationInstance.mean_bandit] at hle
  have hcval : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
  rw [hcval] at hle
  refine hle.trans_eq (congrArg (fun z ↦ 2 * (k : ℝ) * ((t : ℝ) + 1) ^ 2 * exp z) ?_)
  ring

/-- **Summable deviations of the empirical means under direct tracking.** Let $\mu$ be a
Bernoulli identification instance on $k > 0$ arms, with success probabilities $p_a \in (0, 1)$,
and run the direct-tracking policy with square-root forced exploration and any measurable target
allocations. For $\eta > 0$ and $\xi > 0$, let $q_t$ be the probability that some round $s$ with
$\eta t \le s \le t$ has an arm $a$ whose empirical mean after $s$ rounds satisfies
$|\hat\mu_a(s) - p_a| \ge \xi$. Then $\sum_t q_t < \infty$.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027 (2016), Appendix D.1,
Lemma 19 (PDF p. 28), and its proof in Appendix D.2 (PDF p. 30),
[publisher copy](https://proceedings.mlr.press/v49/garivier16a.pdf) (states
$\mathbb P(\mathcal E_T^c) \le B T \exp(-C T^{1/8})$ for the window $T^{1/4} \le t \le T$); the
source does not state this linear window or the summability. -/
theorem summable_dTracking_badEstimateWindow (μ : BernoulliIdentificationInstance k)
    (w : ∀ n, History k n → PMF (Fin k)) (hw : ∀ n a, Measurable fun h ↦ (w n h a).toReal)
    {η ξ : ℝ} (hη : 0 < η) (hξ : 0 < ξ) :
    Summable fun t : ℕ ↦ (trajectoryLaw μ.bandit (dTrackingPolicy w hw)).real
      {ω | ∃ s : ℕ, η * (t : ℝ) ≤ s ∧ s ≤ t ∧
        ∃ a : Fin k, ξ ≤ |empiricalArmMeans (Trajectory.prefix s ω) a - (μ.prob a : ℝ)|} := by
  have hρ : 0 < 2 * ξ ^ 2 := by positivity
  have hbound := (summable_sq_mul_exp_neg_sqrt hρ hη).mul_left
    (2 * k * exp ((k / 2 + 1) * (2 * ξ ^ 2)))
  refine Summable.of_nonneg_of_le (fun t ↦ measureReal_nonneg) (fun t ↦ ?_) hbound
  refine (dTracking_real_badEstimateWindow_le μ w hw η hξ.le t).trans_eq ?_
  have hsplit : -(2 * ξ ^ 2 * (Real.sqrt (η * t) - k / 2 - 1)) =
      (k / 2 + 1) * (2 * ξ ^ 2) + -(2 * ξ ^ 2 * Real.sqrt (η * t)) := by ring
  rw [hsplit, exp_add]
  ring

end Summable

end Cslib.MachineLearning.Bandit
