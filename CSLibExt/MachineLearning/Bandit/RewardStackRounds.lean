/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.RewardStack

/-!
# Rounds of the reward-stack model

Facts about the rounds of a history and about the reward-stack model `rewardStackLaw ν π n` that
hold for every policy `π`, randomized or not:

* `pullCount_take`: the pull count over the first `t` rounds of a history, as a count of rounds.
* `card_filter_pullCount_take_lt_le`: in a history, the rounds in which arm `i` is chosen while
  its pull count over the earlier rounds is below `K` number at most `K`.
* `ae_sum_reward_eq_sum_stack`: almost surely, the rewards of arm `i` in the history are the first
  `T_i` entries of `i`'s stack, where `T_i` is the pull count of `i`.
* `rewardStackLaw_take_mem_action_eq`: the probability that the stacks and the first `t` rounds lie
  in a measurable set `S` and that arm `i` is chosen at round `t` is the integral over `S` of the
  probability `π.kernel t h {i}` that the policy chooses `i` after the history `h`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ}

section PullCount

/- The pull count of arm `i` over the first `t ≤ n` rounds of a history `h` of `n` rounds is the
number of rounds `s < t` of `h` in which `i` is chosen. -/
theorem pullCount_take {n t : ℕ} (ht : t ≤ n) (i : Fin k) (h : History k n) :
    pullCount i (Fin.take t ht h) = #{s : Fin n | (s : ℕ) < t ∧ (h s).1 = i} := by
  rw [pullCount]
  refine card_bij (fun s _ ↦ Fin.castLE ht s) ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact ⟨s.isLt, by simpa [Fin.take_apply] using hs⟩
  · intro a _ b _ hab
    exact Fin.castLE_injective ht hab
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    refine ⟨⟨s, hs.1⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    simpa [Fin.take_apply] using hs.2

/- In a history `h` of `n` rounds, if arm `i` is chosen at round `t` and `t < t'`, then the pull
count of `i` over the first `t` rounds is smaller than over the first `t'` rounds. -/
theorem pullCount_take_lt_pullCount_take {n : ℕ} (h : History k n) {i : Fin k} {t t' : Fin n}
    (hti : (h t).1 = i) (htt' : t < t') :
    pullCount i (Fin.take t t.isLt.le h) < pullCount i (Fin.take t' t'.isLt.le h) := by
  rw [pullCount_take, pullCount_take]
  refine card_lt_card ⟨fun s hs ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact ⟨hs.1.trans htt', hs.2⟩
  · have := hsub (show t ∈ _ by simp [htt', hti])
    simp at this

/- In a history `h` of `n` rounds, the rounds `t` in which arm `i` is chosen while the pull count
of `i` over the rounds before `t` is below `K` number at most `K`. -/
theorem card_filter_pullCount_take_lt_le {n : ℕ} (h : History k n) (i : Fin k) (K : ℕ) :
    #{t : Fin n | (h t).1 = i ∧ pullCount i (Fin.take t t.isLt.le h) < K} ≤ K := by
  calc #{t : Fin n | (h t).1 = i ∧ pullCount i (Fin.take t t.isLt.le h) < K}
      ≤ #(range K) := by
        refine card_le_card_of_injOn (fun t ↦ pullCount i (Fin.take t t.isLt.le h)) ?_ ?_
        · intro t ht
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht
          simpa using ht.2
        · intro t ht t' ht' heq
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ht'
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact (pullCount_take_lt_pullCount_take h ht.1 hlt).ne heq
          · exact (pullCount_take_lt_pullCount_take h ht'.1 hlt).ne heq.symm
    _ = K := card_range K

end PullCount

variable (ν : StochasticBandit k) (π : Policy k)

section Rounds

/- The sum of the rewards of the rounds of a history in which arm `i` is chosen, and the sum of
the first `T_i` entries of `i`'s stack, where `T_i` is the pull count of `i`, are measurable in the
stacks and the history. -/
private theorem measurable_sum_reward_sum_stack (n : ℕ) (i : Fin k) :
    Measurable (fun p : (ℕ → Fin k → ℝ) × History k n ↦
      ∑ s, if (p.2 s).1 = i then (p.2 s).2 else 0) ∧
    Measurable (fun p : (ℕ → Fin k → ℝ) × History k n ↦
      ∑ j ∈ range (pullCount i p.2), p.1 j i) := by
  have hs : ∀ s, Measurable fun p : (ℕ → Fin k → ℝ) × History k n ↦ p.2 s :=
    fun s ↦ (measurable_pi_apply s).comp measurable_snd
  refine ⟨Finset.measurable_sum _ fun s _ ↦ Measurable.ite ?_ (hs s).snd measurable_const, ?_⟩
  · exact (hs s).fst (measurableSet_singleton i)
  · have hF : Measurable (fun q : (ℕ → Fin k → ℝ) × ℕ ↦ ∑ j ∈ range q.2, q.1 j i) :=
      measurable_from_prod_countable_left fun m ↦
        Finset.measurable_sum (range m) fun j _ ↦
          (measurable_pi_apply i).comp (measurable_pi_apply j)
    exact hF.comp (measurable_fst.prodMk ((measurable_pullCount i).comp measurable_snd))

/- Under the reward-stack model, almost surely, for every arm `i`, the sum of the rewards of the
rounds of the history in which `i` is chosen is the sum of the first `T_i` entries of `i`'s
stack, where `T_i` is the pull count of `i` in the history. -/
theorem ae_sum_reward_eq_sum_stack (n : ℕ) :
    ∀ᵐ p ∂rewardStackLaw ν π n, ∀ i,
      (∑ s, if (p.2 s).1 = i then (p.2 s).2 else 0) = ∑ j ∈ range (pullCount i p.2), p.1 j i := by
  induction n with
  | zero =>
    refine ae_of_all _ fun p i ↦ ?_
    simp [pullCount]
  | succ n ih =>
    have hS : MeasurableSet {p : (ℕ → Fin k → ℝ) × History k (n + 1) | ∀ i,
        (∑ s, if (p.2 s).1 = i then (p.2 s).2 else 0) =
          ∑ j ∈ range (pullCount i p.2), p.1 j i} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
        (measurable_sum_reward_sum_stack (n + 1) i).1 (measurable_sum_reward_sum_stack (n + 1) i).2
    rw [rewardStackLaw_succ, ae_map_iff (measurable_step n).aemeasurable hS]
    have ih' : ∀ᵐ q ∂(rewardStackLaw ν π n ⊗ₘ Kernel.prodMkLeft (ℕ → Fin k → ℝ) (π.kernel n)),
        ∀ i, (∑ s, if (q.1.2 s).1 = i then (q.1.2 s).2 else 0) =
          ∑ j ∈ range (pullCount i q.1.2), q.1.1 j i := by
      have h := ih
      rw [← Measure.fst_compProd (rewardStackLaw ν π n)
        (Kernel.prodMkLeft (ℕ → Fin k → ℝ) (π.kernel n)), Measure.fst] at h
      exact ae_of_ae_map measurable_fst.aemeasurable h
    filter_upwards [ih'] with q hq i
    simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, pullCount_snoc, hq i]
    by_cases ha : q.2 = i
    · subst ha
      simp [sum_range_succ]
    · simp [ha]

/- Under the reward-stack model of horizon `n`, for a round `t < n` (counted from zero), a
measurable set `S` of pairs of stacks and histories of `t` rounds, and an arm `i`: the probability
that the stacks and the first `t` rounds lie in `S` and that `i` is chosen at round `t` is the
integral over `S`, under the reward-stack model of horizon `t`, of the probability
`π.kernel t h {i}` that the policy chooses `i` after the history `h`. -/
theorem rewardStackLaw_take_mem_action_eq {n t : ℕ} (ht : t < n)
    {S : Set ((ℕ → Fin k → ℝ) × History k t)} (hS : MeasurableSet S) (i : Fin k) :
    rewardStackLaw ν π n {p | (p.1, Fin.take t ht.le p.2) ∈ S ∧ (p.2 ⟨t, ht⟩).1 = i} =
      ∫⁻ q in S, π.kernel t q.2 {i} ∂rewardStackLaw ν π t := by
  have hf : Measurable (fun p : (ℕ → Fin k → ℝ) × History k n ↦
      ((p.1, Fin.take t ht.le p.2), (p.2 ⟨t, ht⟩).1)) :=
    (measurable_fst.prodMk ((History.measurable_take _ _).comp measurable_snd)).prodMk
      ((measurable_pi_apply _).comp measurable_snd).fst
  have hset : {p : (ℕ → Fin k → ℝ) × History k n |
      (p.1, Fin.take t ht.le p.2) ∈ S ∧ (p.2 ⟨t, ht⟩).1 = i} =
      (fun p : (ℕ → Fin k → ℝ) × History k n ↦
        ((p.1, Fin.take t ht.le p.2), (p.2 ⟨t, ht⟩).1)) ⁻¹' (S ×ˢ {i}) := by
    ext p
    simp
  rw [hset, ← Measure.map_apply hf (hS.prod (measurableSet_singleton i)),
    map_take_action_rewardStackLaw ν π ⟨t, ht⟩,
    Measure.compProd_apply_prod hS (measurableSet_singleton i)]
  rfl

/- For any measure on the histories of `n` rounds, the lower Lebesgue integral of the pull
count of arm `i` is the sum, over the rounds `t`, of the measure of the histories in which `i` is
chosen at round `t`. -/
theorem lintegral_pullCount {n : ℕ} (μ : Measure (History k n)) (i : Fin k) :
    ∫⁻ h, (pullCount i h : ℝ≥0∞) ∂μ = ∑ t : Fin n, μ {h | (h t).1 = i} := by
  have hmeas : ∀ t : Fin n, MeasurableSet {h : History k n | (h t).1 = i} :=
    fun t ↦ ((measurable_pi_apply t).fst :
      Measurable fun h : History k n ↦ (h t).1) (measurableSet_singleton i)
  have key : ∀ h : History k n, (pullCount i h : ℝ≥0∞) =
      ∑ t : Fin n, {h : History k n | (h t).1 = i}.indicator 1 h := by
    intro h
    rw [pullCount, card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine sum_congr rfl fun t _ ↦ ?_
    by_cases ht : (h t).1 = i <;> simp [ht, Set.indicator]
  simp_rw [key]
  rw [lintegral_finsetSum _ fun t _ ↦ (measurable_one.indicator (hmeas t))]
  exact sum_congr rfl fun t _ ↦ lintegral_indicator_one (hmeas t)

/- Under the reward-stack model of horizon `n`, the expected number of rounds in which arm `i` is
chosen while its pull count over the earlier rounds is below `K` is at most `K`: the sum over the
rounds `t` of the probability of that event at round `t` is at most `K`. -/
theorem sum_rewardStackLaw_pullCount_take_lt_le {n : ℕ} (i : Fin k) (K : ℕ) :
    ∑ t : Fin n, rewardStackLaw ν π n
        {p | (p.2 t).1 = i ∧ pullCount i (Fin.take t t.isLt.le p.2) < K} ≤ K := by
  have hmeas : ∀ t : Fin n, MeasurableSet {p : (ℕ → Fin k → ℝ) × History k n |
      (p.2 t).1 = i ∧ pullCount i (Fin.take t t.isLt.le p.2) < K} := by
    intro t
    have ht : Measurable fun p : (ℕ → Fin k → ℝ) × History k n ↦ (p.2 t).1 :=
      ((measurable_pi_apply t).comp measurable_snd).fst
    have hc : Measurable fun p : (ℕ → Fin k → ℝ) × History k n ↦
        pullCount i (Fin.take t t.isLt.le p.2) :=
      (measurable_pullCount i).comp ((History.measurable_take _ _).comp measurable_snd)
    exact (ht (measurableSet_singleton i)).inter (hc measurableSet_Iio)
  calc ∑ t : Fin n, rewardStackLaw ν π n
        {p | (p.2 t).1 = i ∧ pullCount i (Fin.take t t.isLt.le p.2) < K}
      = ∫⁻ p, ∑ t : Fin n, {p : (ℕ → Fin k → ℝ) × History k n |
          (p.2 t).1 = i ∧ pullCount i (Fin.take t t.isLt.le p.2) < K}.indicator 1 p
          ∂rewardStackLaw ν π n := by
        rw [lintegral_finsetSum _ fun t _ ↦ (measurable_one.indicator (hmeas t))]
        exact sum_congr rfl fun t _ ↦ (lintegral_indicator_one (hmeas t)).symm
    _ ≤ ∫⁻ _p, (K : ℝ≥0∞) ∂rewardStackLaw ν π n := by
        refine lintegral_mono fun p ↦ ?_
        have hcard := card_filter_pullCount_take_lt_le p.2 i K
        calc ∑ t : Fin n, {p : (ℕ → Fin k → ℝ) × History k n |
              (p.2 t).1 = i ∧ pullCount i (Fin.take t t.isLt.le p.2) < K}.indicator 1 p
            = ((#{t : Fin n | (p.2 t).1 = i ∧ pullCount i (Fin.take t t.isLt.le p.2) < K} : ℕ) :
                ℝ≥0∞) := by
              rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
              refine sum_congr rfl fun t _ ↦ ?_
              by_cases ht : (p.2 t).1 = i ∧ pullCount i (Fin.take t t.isLt.le p.2) < K <;>
                simp [ht, Set.indicator]
          _ ≤ K := by exact_mod_cast hcard
    _ = K := by simp

end Rounds

end Cslib.MachineLearning.Bandit
