/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.TrackAndStop
import Mathlib.Tactic

/-!
# Tests for the Bernoulli Chernoff stopping rule

The threshold for two arms; the decision on the counts `(5, 0)` against `(0, 5)`; a trajectory
alternating arm `0` with reward `1` and arm `1` with reward `0`, on which the rule stops by
round `10` and recommends arm `0`; a trajectory that never pulls arm `1` and never stops; the counts
`(4, 0)` against `(0, 4)`, whose statistic `8 log 2` exceeds the threshold `log 32` after eight
rounds at risk `1/2`; and the error bound for the two-armed Bernoulli bandit with means `1/3` and
`2/3`, under an adaptive policy and under every policy.
-/

public section

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
  Cslib.MachineLearning.Bandit.TrackAndStop MathlibExt.Probability.Statistics
  MathlibExt.InformationTheory

namespace CSLibExtTest.MachineLearning.Bandit.TrackAndStop

/-! ### Threshold and decision -/

-- Two-arm risk does not pay for two competitors. At the tenth look and 5% error the
-- likelihood-ratio threshold is 400, not 800.
private theorem threshold_ten : bernoulliThreshold 2 10 (1 / 20) = Real.log 400 := by
  norm_num [bernoulliThreshold]

private theorem threshold_nonneg (t : ℕ) : 0 ≤ bernoulliThreshold 2 t (1 / 20) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [bernoulliThreshold]
  · have h1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have e : (2 : ℝ) * ((2 - 1 : ℕ) : ℝ) * t / (1 / 20) = 40 * t := by norm_num; ring
    unfold bernoulliThreshold
    rw [e]
    exact Real.log_nonneg (by linarith)

/-- Five successes against five failures: the statistic is `10 log 2` (the empirical means are
`1` and `0`, the pooled mean `1/2`). -/
private theorem pairStatistic_five : pairStatistic 5 0 0 5 = 10 * Real.log 2 := by
  have e1 : empiricalMean 5 0 = 1 := Subtype.ext (by norm_num [empiricalMean])
  have e0 : empiricalMean 0 5 = 0 := Subtype.ext (by norm_num [empiricalMean])
  have eh : ((empiricalMean (5 + 0) (0 + 5) : unitInterval) : ℝ) = 1 / 2 := by
    norm_num [empiricalMean]
  have hp0 : empiricalMean (5 + 0) (0 + 5) ≠ 0 := fun h => by
    have := congrArg (fun x : unitInterval => (x : ℝ)) h
    norm_num [eh] at this
  have hp1 : empiricalMean (5 + 0) (0 + 5) ≠ 1 := fun h => by
    have := congrArg (fun x : unitInterval => (x : ℝ)) h
    norm_num [eh] at this
  have k1 : (binaryRelativeEntropy 1 (empiricalMean (5 + 0) (0 + 5))).toReal = Real.log 2 := by
    rw [binaryRelativeEntropy_eq_ofReal _ _ (fun h => absurd h hp0) (fun h => absurd h hp1), eh,
      Set.Icc.coe_one, show (1 : ℝ) * Real.log (1 / (1 / 2)) +
        (1 - 1) * Real.log ((1 - 1) / (1 - 1 / 2)) = Real.log 2 by norm_num]
    exact ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))
  have k0 : (binaryRelativeEntropy 0 (empiricalMean (5 + 0) (0 + 5))).toReal = Real.log 2 := by
    rw [binaryRelativeEntropy_eq_ofReal _ _ (fun h => absurd h hp0) (fun h => absurd h hp1), eh,
      Set.Icc.coe_zero, show (0 : ℝ) * Real.log (0 / (1 / 2)) +
        (1 - 0) * Real.log ((1 - 0) / (1 - 1 / 2)) = Real.log 2 by norm_num]
    exact ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))
  unfold pairStatistic
  rw [ite_eq_right (by norm_num), e1, e0, ite_eq_left (by simp), k1, k0]
  push_cast
  ring

private theorem log_four_hundred_lt : Real.log 400 < pairStatistic 5 0 0 5 := by
  rw [pairStatistic_five, show (10 : ℝ) * Real.log 2 = Real.log (2 ^ 10) by
    rw [Real.log_pow]; norm_num]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- `chooseCounts` on the counts `(5, 0)` and `(0, 5)` at the threshold `log 400`: arm `0`
qualifies, and arm `1` cannot, since a positive statistic of arm `1` against arm `0` would order
the empirical means `1 < 0`. -/
private theorem chooseCounts_five :
    chooseCounts (Real.log 400) ![5, 0] ![0, 5] = some (0 : Fin 2) := by
  have hex : ∃ a : Fin 2, ∀ b, b ≠ a →
      Real.log 400 < pairStatistic (![5, 0] a) (![0, 5] a) (![5, 0] b) (![0, 5] b) := by
    refine ⟨0, fun b hb => ?_⟩
    fin_cases b
    · exact absurd rfl hb
    · simpa using log_four_hundred_lt
  have huniq : ∀ a : Fin 2, (∀ b, b ≠ a →
      Real.log 400 < pairStatistic (![5, 0] a) (![0, 5] a) (![5, 0] b) (![0, 5] b)) → a = 0 := by
    intro a ha
    fin_cases a
    · rfl
    · exfalso
      have h := ha 0 (by decide)
      simp only [Matrix.cons_val_zero] at h
      have hpos : 0 < pairStatistic 0 5 5 0 := (Real.log_pos (by norm_num)).trans h
      have := (empiricalMean_lt_of_pairStatistic_pos hpos).2.2
      norm_num [empiricalMean] at this
  unfold chooseCounts
  rw [dite_eq_left hex]
  exact congrArg some (huniq _ hex.choose_spec)

/-! ### A trajectory on which the rule stops -/

/-- Arm `0` with reward `1` in even rounds and arm `1` with reward `0` in odd rounds. -/
noncomputable def stopPath : Trajectory 2 :=
  fun n => if n % 2 = 0 then ((0 : Fin 2), (1 : ℝ)) else (1, 0)

private theorem successCount_zero_stop :
    successCount (0 : Fin 2) (Trajectory.prefix 10 stopPath) = 5 := by
  rw [successCount_eq_sum]
  simp [Fin.sum_univ_succ, Trajectory.prefix, stopPath]

private theorem successCount_one_stop (t : ℕ) :
    successCount (1 : Fin 2) (Trajectory.prefix t stopPath) = 0 := by
  rw [successCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  simp only [Trajectory.prefix, stopPath]
  split_ifs <;> simp

private theorem pullCount_zero_stop :
    pullCount (0 : Fin 2) (Trajectory.prefix 10 stopPath) = 5 := by
  rw [pullCount_eq_sum]
  simp [Fin.sum_univ_succ, Trajectory.prefix, stopPath]

private theorem pullCount_one_stop :
    pullCount (1 : Fin 2) (Trajectory.prefix 10 stopPath) = 5 := by
  rw [pullCount_eq_sum]
  simp [Fin.sum_univ_succ, Trajectory.prefix, stopPath]

private theorem failCount_zero_stop :
    failCount (0 : Fin 2) (Trajectory.prefix 10 stopPath) = 0 := by
  have h := successCount_add_failCount (0 : Fin 2) (Trajectory.prefix 10 stopPath)
  rw [successCount_zero_stop, pullCount_zero_stop] at h
  omega

private theorem failCount_one_stop :
    failCount (1 : Fin 2) (Trajectory.prefix 10 stopPath) = 5 := by
  have h := successCount_add_failCount (1 : Fin 2) (Trajectory.prefix 10 stopPath)
  rw [successCount_one_stop, pullCount_one_stop] at h
  omega

-- `chernoffCandidate` after ten rounds of `stopPath` at risk `1/20`: arm `0`.
private theorem candidate_stop :
    chernoffCandidate (1 / 20) (Trajectory.prefix 10 stopPath) = some (0 : Fin 2) := by
  have hs : (fun i => successCount i (Trajectory.prefix 10 stopPath)) = ![5, 0] := by
    funext i
    fin_cases i
    · exact successCount_zero_stop
    · exact successCount_one_stop 10
  have hf : (fun i => failCount i (Trajectory.prefix 10 stopPath)) = ![0, 5] := by
    funext i
    fin_cases i
    · exact failCount_zero_stop
    · exact failCount_one_stop
  rw [chernoffCandidate, hs, hf, threshold_ten]
  exact chooseCounts_five

-- `chernoffTime`: the rule stops on `stopPath` by round `10`.
private theorem chernoffTime_stop_le :
    chernoffTime 2 (1 / 20) stopPath ≤ ((10 : ℕ) : WithTop ℕ) := by
  unfold chernoffTime
  refine hittingAfter_le_of_mem (by norm_num) ?_
  change (chernoffCandidate (1 / 20) (Trajectory.prefix 10 stopPath)).isSome ∈ ({true} : Set Bool)
  rw [candidate_stop]
  rfl

-- `isStoppingTime_chernoffTime`: stopping by round `10` is an event of the first ten
-- observations, and `stopPath` belongs to it.
example : MeasurableSet[observationFiltration 2 10]
      {ω | chernoffTime 2 (1 / 20) ω ≤ ((10 : ℕ) : WithTop ℕ)} ∧
    stopPath ∈ {ω | chernoffTime 2 (1 / 20) ω ≤ ((10 : ℕ) : WithTop ℕ)} :=
  ⟨isStoppingTime_chernoffTime (1 / 20) 10, chernoffTime_stop_le⟩

-- On `stopPath`, no candidate at any time is arm `1`: a positive statistic of arm `1`, which never
-- succeeds, against arm `0` would make the empirical mean of arm `0` negative.
private theorem candidate_ne_one (t : ℕ) :
    chernoffCandidate (1 / 20) (Trajectory.prefix t stopPath) ≠ some (1 : Fin 2) := by
  intro h
  unfold chernoffCandidate chooseCounts at h
  split at h
  · rename_i hex
    have hspec := hex.choose_spec
    rw [Option.some.inj h] at hspec
    have h1 := hspec 0 (by decide)
    simp only [successCount_one_stop] at h1
    have hpos := (threshold_nonneg t).trans_lt h1
    have hlt := (empiricalMean_lt_of_pairStatistic_pos hpos).2.2
    have h0 : ((empiricalMean 0 (failCount (1 : Fin 2) (Trajectory.prefix t stopPath)) :
        unitInterval) : ℝ) = 0 := by
      simp [empiricalMean]
    rw [h0] at hlt
    exact absurd hlt (not_lt.2 (unitInterval.nonneg _))
  · exact absurd h (by simp)

-- `chernoffRecommendation` and `chernoffRecommendation_eq_none_iff` on `stopPath`: the stop is
-- finite, so an arm is returned, and that arm is arm `0`.
private theorem recommendation_stop :
    chernoffRecommendation (1 / 20) stopPath = some (0 : Fin 2) := by
  have hne : chernoffTime 2 (1 / 20) stopPath ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top chernoffTime_stop_le
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp
    (fun h => hne ((chernoffRecommendation_eq_none_iff _ _).mp h))
  have hcand : chernoffCandidate (1 / 20)
      (Trajectory.prefix ((chernoffTime 2 (1 / 20) stopPath).untop hne) stopPath) = some a := by
    rw [← ha, chernoffRecommendation, dite_eq_right hne]
  rw [ha]
  fin_cases a
  · rfl
  · exact absurd hcand (candidate_ne_one _)

-- `measurableSet_chernoffRecommendation`: the event of recommending arm `0` is measurable and
-- contains `stopPath`.
example : MeasurableSet {ω : Trajectory 2 | chernoffRecommendation (1 / 20) ω = some 0} ∧
    stopPath ∈ {ω : Trajectory 2 | chernoffRecommendation (1 / 20) ω = some 0} :=
  ⟨measurableSet_chernoffRecommendation (1 / 20) 0, recommendation_stop⟩

/-! ### A trajectory on which the rule never stops -/

/-- Always arm `0`, always reward `1`: arm `1` is never pulled. -/
noncomputable def armZeroPath : Trajectory 2 := fun _ => ((0 : Fin 2), (1 : ℝ))

-- `chernoffTime_eq_top_of_neverPulled` and `chernoffRecommendation_eq_none_iff`: there is no
-- comparison with arm `1`, so the rule never stops and returns no arm.
example : chernoffTime 2 (1 / 20) armZeroPath = ⊤ ∧
    chernoffRecommendation (1 / 20) armZeroPath = none := by
  have h := chernoffTime_eq_top_of_neverPulled (k := 2) le_rfl (δ := 1 / 20)
    ⟨by norm_num, by norm_num⟩ 1 armZeroPath
    (fun t => by simp [pullCount, Trajectory.prefix, armZeroPath])
  exact ⟨h, (chernoffRecommendation_eq_none_iff _ _).mpr h⟩

/-! ### A stop after eight rounds at risk `1/2` -/

private theorem mean_four_zero : ((empiricalMean 4 0 : unitInterval) : ℝ) = 1 := by
  norm_num [empiricalMean]

private theorem mean_zero_four : ((empiricalMean 0 4 : unitInterval) : ℝ) = 0 := by
  norm_num [empiricalMean]

private theorem mean_pooled : ((empiricalMean (4 + 0) (0 + 4) : unitInterval) : ℝ) = 1 / 2 := by
  norm_num [empiricalMean]

private theorem pooled_ne_zero : empiricalMean (4 + 0) (0 + 4) ≠ 0 := fun h => by
  have := congrArg Subtype.val h; rw [mean_pooled] at this; norm_num at this

private theorem pooled_ne_one : empiricalMean (4 + 0) (0 + 4) ≠ 1 := fun h => by
  have := congrArg Subtype.val h; rw [mean_pooled] at this; norm_num at this

private theorem divergence_one_half : (binaryRelativeEntropy (empiricalMean 4 0)
    (empiricalMean (4 + 0) (0 + 4))).toReal = Real.log 2 := by
  rw [binaryRelativeEntropy_eq_ofReal _ _ (fun h => absurd h pooled_ne_zero)
    (fun h => absurd h pooled_ne_one), mean_four_zero, mean_pooled]
  have key : (1 : ℝ) * Real.log (1 / (1 / 2)) + (1 - 1) * Real.log ((1 - 1) / (1 - 1 / 2)) =
      Real.log 2 := by norm_num
  rw [key, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]

private theorem divergence_zero_half : (binaryRelativeEntropy (empiricalMean 0 4)
    (empiricalMean (4 + 0) (0 + 4))).toReal = Real.log 2 := by
  rw [binaryRelativeEntropy_eq_ofReal _ _ (fun h => absurd h pooled_ne_zero)
    (fun h => absurd h pooled_ne_one), mean_zero_four, mean_pooled]
  have key : (0 : ℝ) * Real.log (0 / (1 / 2)) + (1 - 0) * Real.log ((1 - 0) / (1 - 1 / 2)) =
      Real.log 2 := by norm_num
  rw [key, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]

-- The rule can stop: after eight rounds with four successes on arm 0 and four failures on
-- arm 1, the pair statistic $8\log 2$ exceeds the threshold $\log 32$ at $\delta = 1/2$.
example : bernoulliThreshold 2 8 (1 / 2) < pairStatistic 4 0 0 4 := by
  have hle : ((empiricalMean 0 4 : unitInterval) : ℝ) ≤ empiricalMean 4 0 := by
    rw [mean_four_zero, mean_zero_four]; norm_num
  have hβ : bernoulliThreshold 2 8 (1 / 2) = Real.log 32 := by norm_num [bernoulliThreshold]
  rw [pairStatistic, ite_eq_right (by norm_num), ite_eq_left hle, divergence_one_half,
    divergence_zero_half, hβ]
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  push_cast
  nlinarith [h32, hl]

/-! ### The error bound on the two-armed Bernoulli bandit with means `1/3` and `2/3` -/

private noncomputable def twoArmMeans (i : Fin 2) : unitInterval :=
  if i = 0 then ⟨1 / 3, by constructor <;> norm_num⟩ else ⟨2 / 3, by constructor <;> norm_num⟩

private noncomputable def twoArmExperiment : StochasticBandit 2 where
  law i := ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 (twoArmMeans i)
  isProbabilityMeasure_law _ := inferInstance

private theorem twoArmMeans_mem (i : Fin 2) : (twoArmMeans i : ℝ) ∈ Set.Ioo 0 1 := by
  fin_cases i <;> norm_num [twoArmMeans, Set.mem_Ioo]

private theorem twoArmMeans_lt (i : Fin 2) (hi : i ≠ 1) : twoArmMeans i < twoArmMeans 1 := by
  fin_cases i <;> norm_num [twoArmMeans, Subtype.mk_lt_mk] at *

/-- An adaptive policy: pull arm `0` if it has had at most as many failures as arm `1`, else arm
`1`. -/
private noncomputable def fewerFailures : Policy 2 where
  kernel t := Kernel.deterministic
    (fun h : History 2 t => if failCount (0 : Fin 2) h ≤ failCount (1 : Fin 2) h then 0 else 1)
    ((measurable_of_countable fun c : ℕ × ℕ => if c.1 ≤ c.2 then (0 : Fin 2) else 1).comp
      ((measurable_failCount 0).prodMk (measurable_failCount 1)))
  isMarkovKernel_kernel _ := inferInstance

-- `chernoffRecommendation_error_le` under the adaptive policy: the rule stops with arm `0`, the
-- inferior arm, with probability at most 5%.
example : (trajectoryLaw twoArmExperiment fewerFailures).real
    {ω | ∃ a : Fin 2, a ≠ 1 ∧ chernoffRecommendation (1 / 20) ω = some a} ≤ 1 / 20 :=
  chernoffRecommendation_error_le le_rfl twoArmExperiment fewerFailures (fun _ => rfl)
    twoArmMeans_mem 1 twoArmMeans_lt ⟨by norm_num, by norm_num⟩

-- The same bound for every policy, on the event of recommending arm `0`.
example (π : Policy 2) :
    (trajectoryLaw twoArmExperiment π).real
      {ω | chernoffRecommendation (1 / 20) ω = some (0 : Fin 2)} ≤ 1 / 20 := by
  have h := chernoffRecommendation_error_le (δ := 1 / 20) (by decide : 2 ≤ 2)
    twoArmExperiment π (fun _ => rfl) twoArmMeans_mem 1 twoArmMeans_lt
    (by constructor <;> norm_num)
  refine le_trans (MeasureTheory.measureReal_mono (s₂ := {ω : Trajectory 2 |
    ∃ a : Fin 2, a ≠ 1 ∧ chernoffRecommendation (1 / 20) ω = some a}) ?_
    (MeasureTheory.measure_ne_top _ _)) h
  intro ω hω
  exact ⟨(0 : Fin 2), by decide, hω⟩

end CSLibExtTest.MachineLearning.Bandit.TrackAndStop
