/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.UCB1.PullCountBound
public import CSLibExt.MachineLearning.Bandit.DeterministicPolicy
public import CSLibExt.MachineLearning.Bandit.RegretDecomposition

/-!
# The anytime regret bound for UCB1

On a stochastic `K`-armed bandit whose rewards lie in `[0, 1]`, with means `μ_1, …, μ_K`,
`μ* = max_j μ_j` and gaps `Δ_j = μ* - μ_j`, the expected regret of UCB1 after any number `n` of
plays is at most `8 ∑_{i : μ_i < μ*} ln n / Δ_i + (1 + π² / 3) ∑_j Δ_j` (P. Auer,
N. Cesa-Bianchi and P. Fischer, *Finite-time analysis of the multiarmed bandit problem*, Machine
Learning 47 (2002) 235–256, Theorem 1).

## Main definitions

* `ucb1Policy K`: UCB1 as a policy of the canonical bandit model (`Bandit.Policy`), for `K ≥ 1`.
  After a history of `t` plays it plays arm `t` if `t < K`, and otherwise the least arm maximizing
  `x̄_j + √(2 ln t / n_j)`, where `n_j` is the number of plays of arm `j` in the history and `x̄_j`
  the mean of their rewards: the rule of `ucb1Arm`, read from the history. The index of an arm not
  yet played is `0`, by Lean's conventions `x / 0 = 0` and `√0 = 0`; on the histories that UCB1
  produces, every arm has been played once its first `K` plays are done.

## Main statements

* `regret_ucb1Policy_le`: the regret bound, for rewards in `[0, 1]`, every number `K ≥ 1` of arms
  and every `n`.

## Proof outline

* UCB1 is a deterministic policy, so in the reward-stack model it plays, on the stacks `x`, the
  history `detRun` that its rule produces on `x`, and the expectation of the number `T_i(n)` of
  plays of arm `i`, a bounded function of the history, in the canonical model is its expectation
  on that history under the law of the stacks (`integral_canonicalLaw_eq_integral_detRun`, from
  the equality in law of the two models).
* On the stacks `x`, UCB1 plays the arms of `ucb1Arm` on the stacks `(j, m) ↦ x m j`, a run of
  UCB1 whose plays are measurable, and the entries of the stacks are independent with the reward
  laws of their arms. For rewards in `[0, 1]`, the pull-count bound `integral_count_le` gives that
  the expectation of `T_i(n)` is at most `8 ln n / Δ_i² + 1 + π² / 3` when `Δ_i > 0`.
* The rewards lie in `[0, 1]`, so the means are finite, and the regret decomposition
  `regret_eq_sum_sub_mul_integral_pullCount` gives `R_n = ∑_i Δ_i 𝔼[T_i(n)]`; the arms with
  `Δ_i = 0` contribute `0`, and
  `Δ_i (8 ln n / Δ_i² + 1 + π² / 3) = 8 ln n / Δ_i + (1 + π² / 3) Δ_i` for the others.

## References

* P. Auer, N. Cesa-Bianchi and P. Fischer, *Finite-time analysis of the multiarmed bandit
  problem*, Machine Learning 47 (2002) 235–256, Figure 1 and Theorem 1.
-/

@[expose] public section

namespace Cslib.MachineLearning.UCB1

open MeasureTheory ProbabilityTheory Real Finset Cslib.MachineLearning.Bandit

variable {K : ℕ}

/-! ### UCB1 as a policy of the canonical model -/

/- The total reward of arm `j` in a history. -/
noncomputable def historyReward {t : ℕ} (h : History K t) (j : Fin K) : ℝ :=
  ∑ s, if (h s).1 = j then (h s).2 else 0

/- The UCB1 index of arm `j` after a history of `t` plays: the mean reward of arm `j` in the
history plus the exploration bonus `√(2 ln t / n_j)`, where `n_j ≥ 1` is the number of plays of
arm `j`. For `n_j = 0` it is `0`, by Lean's conventions `x / 0 = 0` and `√0 = 0`. -/
noncomputable def historyIndex {t : ℕ} (h : History K t) (j : Fin K) : ℝ :=
  historyReward h j / pullCount j h + √(2 * log t / pullCount j h)

/- The arm UCB1 plays after a history of `t` plays, for `K ≥ 1` arms: arm `t` if `t < K`, and
otherwise the least arm maximizing the index. -/
noncomputable def historyArm [NeZero K] {t : ℕ} (h : History K t) : Fin K :=
  if ht : t < K then ⟨t, ht⟩ else ((List.finRange K).argmax (historyIndex h)).getD 0

/- The least maximizer of a measurable family of indices is measurable. -/
private lemma measurable_argmax_getD [NeZero K] {β : Type*} [MeasurableSpace β]
    {g : β → Fin K → ℝ} (hg : ∀ j, Measurable fun b ↦ g b j) :
    Measurable fun b ↦ ((List.finRange K).argmax (g b)).getD 0 := by
  refine measurable_to_countable' fun m ↦ ?_
  have hne : ∀ b, ∃ m, (List.finRange K).argmax (g b) = some m :=
    fun b ↦ Option.ne_none_iff_exists'.mp fun h ↦ by
      rw [List.argmax_eq_none, List.finRange_eq_nil_iff] at h
      exact NeZero.ne K h
  have hset : (fun b ↦ ((List.finRange K).argmax (g b)).getD 0) ⁻¹' {m} =
      {b | (∀ a : Fin K, g b a ≤ g b m) ∧
        ∀ a : Fin K, g b m ≤ g b a → (List.finRange K).idxOf m ≤ (List.finRange K).idxOf a} := by
    ext b
    obtain ⟨m', hm'⟩ := hne b
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hm', Option.getD_some, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      obtain ⟨-, h1, h2⟩ := List.argmax_eq_some_iff.mp hm'
      exact ⟨fun a ↦ h1 a (List.mem_finRange a), fun a ha ↦ h2 a (List.mem_finRange a) ha⟩
    · rintro ⟨h1, h2⟩
      have := List.argmax_eq_some_iff.mpr ⟨List.mem_finRange m, fun a _ ↦ h1 a,
        fun a _ ha ↦ h2 a ha⟩
      rw [hm'] at this
      exact Option.some_injective _ this
  rw [hset]
  refine measurableSet_setOfPred.mpr (Measurable.and (Measurable.forall fun a ↦ ?_)
    (Measurable.forall fun a ↦ Measurable.imp ?_ measurable_const))
  · exact measurableSet_setOfPred.mp (measurableSet_le (hg a) (hg m))
  · exact measurableSet_setOfPred.mp (measurableSet_le (hg m) (hg a))

theorem measurable_historyIndex {t : ℕ} (j : Fin K) :
    Measurable fun h : History K t ↦ historyIndex h j := by
  have hc : Measurable fun h : History K t ↦ (pullCount j h : ℝ) :=
    (measurable_of_countable Nat.cast).comp (measurable_pullCount j)
  have hr : Measurable fun h : History K t ↦ historyReward h j :=
    Finset.measurable_sum _ fun s _ ↦ Measurable.ite
      (measurableSet_eq_fun (measurable_pi_apply s).fst measurable_const)
      (measurable_pi_apply s).snd measurable_const
  exact (hr.div hc).add (measurable_const.div hc).sqrt

theorem measurable_historyArm [NeZero K] (t : ℕ) :
    Measurable fun h : History K t ↦ historyArm h := by
  by_cases ht : t < K
  · simp only [historyArm, ht, ↓reduceDIte]
    exact measurable_const
  · simp only [historyArm, ht, ↓reduceDIte]
    exact measurable_argmax_getD measurable_historyIndex

/- UCB1 as a policy of the canonical bandit model: its kernel of round `t + 1` is the point mass
at the arm UCB1 plays after the history of the first `t` rounds. -/
noncomputable def ucb1Policy (K : ℕ) [NeZero K] : Policy K where
  kernel t := Kernel.deterministic (fun h : History K t ↦ historyArm h) (measurable_historyArm t)
  isMarkovKernel_kernel _ := inferInstance

/-! ### The runs of the UCB1 policy on reward stacks -/

/- The arm the deterministic policy `f` plays in round `t + 1` on the stacks `x`. -/
private def stackArm (f : (t : ℕ) → History K t → Fin K) (x : ℕ → Fin K → ℝ) (t : ℕ) : Fin K :=
  f t (detRun f x t)

private theorem pullCount_detRun (f : (t : ℕ) → History K t → Fin K) (x : ℕ → Fin K → ℝ)
    (j : Fin K) : ∀ n, pullCount j (detRun f x n) = Nat.count (stackArm f x · = j) n
  | 0 => by simp [pullCount]
  | n + 1 => by
    rw [detRun_succ, pullCount_snoc, pullCount_detRun f x j n, Nat.count_succ]
    rfl

private theorem historyReward_detRun (f : (t : ℕ) → History K t → Fin K) (x : ℕ → Fin K → ℝ)
    (j : Fin K) : ∀ n, historyReward (detRun f x n) j =
      ∑ m ∈ range (Nat.count (stackArm f x · = j) n), x m j
  | 0 => by simp [historyReward]
  | n + 1 => by
    have hs : historyReward (detRun f x (n + 1)) j = historyReward (detRun f x n) j +
        if stackArm f x n = j then x (Nat.count (stackArm f x · = stackArm f x n) n)
          (stackArm f x n) else 0 := by
      rw [historyReward, Fin.sum_univ_castSucc, historyReward]
      simp only [detRun_succ, Fin.snoc_castSucc, Fin.snoc_last, pullCount_detRun]
      rfl
    rw [hs, historyReward_detRun f x j n, Nat.count_succ]
    by_cases h : stackArm f x n = j
    · subst h
      simp [sum_range_succ]
    · simp [h]

/- On the stacks `x`, the UCB1 policy plays the arms of `ucb1Arm` on the stacks `(j, m) ↦ x m j`,
whose `m`-th entry of arm `j` (counted from `0`) is the entry `x m j` of the reward-stack
model. -/
private theorem stackArm_historyArm [NeZero K] (x : ℕ → Fin K → ℝ) (t : ℕ) :
    stackArm (fun t (h : History K t) ↦ historyArm h) x t = ucb1Arm (fun j m ↦ x m j) t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  have hcount : ∀ j, Nat.count (stackArm (fun t (h : History K t) ↦ historyArm h) x · = j) t =
      Nat.count (ucb1Arm (fun j m ↦ x m j) · = j) t := by
    intro j
    simp only [Nat.count_eq_card_filter_range]
    congr 1
    exact Finset.filter_congr fun s hs ↦ by rw [ih s (mem_range.mp hs)]
  have hidx : historyIndex (detRun (fun t (h : History K t) ↦ historyArm h) x t) =
      ucb1Index (fun j m ↦ x m j) t fun j ↦ Nat.count (ucb1Arm (fun j m ↦ x m j) · = j) t := by
    funext j
    rw [historyIndex, historyReward_detRun, pullCount_detRun, hcount, ucb1Index]
  have hc : (fun j ↦ ((range t).attach.filter fun u ↦ ucb1Arm (fun j m ↦ x m j) u.1 = j).card) =
      fun j ↦ Nat.count (ucb1Arm (fun j m ↦ x m j) · = j) t := by
    funext j
    rw [Nat.count_eq_card_filter_range, filter_attach (fun u ↦ ucb1Arm (fun j m ↦ x m j) u = j),
      card_map, card_attach]
  conv_rhs => rw [ucb1Arm.eq_1, hc]
  rw [stackArm, historyArm, hidx]

/-! ### The regret bound -/

/- For rewards in `[0, 1]`, the expected number of plays of a suboptimal arm `i`, with gap
`Δ_i = μ* - μ_i > 0`, by the UCB1 policy in the canonical model is at most
`8 ln n / Δ_i² + 1 + π² / 3`. -/
theorem integral_pullCount_ucb1Policy_le [NeZero K] (ν : StochasticBandit K)
    (hν : ∀ j, ∀ᵐ r ∂ν.law j, r ∈ Set.Icc (0 : ℝ) 1) {i : Fin K} (hi : ν.mean i < ν.maxMean)
    (n : ℕ) :
    ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν (ucb1Policy K) n ≤
      8 * log n / (ν.maxMean - ν.mean i) ^ 2 + 1 + π ^ 2 / 3 := by
  set F : (t : ℕ) → History K t → Fin K := fun t h ↦ historyArm h with hFdef
  have hF : ∀ t, Measurable (F t) := measurable_historyArm
  set P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law with hPdef
  have hm : Measurable fun h : History K n ↦ (pullCount i h : ℝ) :=
    (measurable_of_countable Nat.cast).comp (measurable_pullCount i)
  have hsup : (⨆ j, ∫ r, r ∂ν.law j) = ν.maxMean := (sup'_univ_eq_ciSup ν.mean).symm
  have hT : Measurable fun x : ℕ → Fin K → ℝ ↦ fun j m ↦ x m j :=
    measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun m ↦
      (measurable_pi_apply j).comp (measurable_pi_apply m)
  have hbound := integral_count_le (P := P) (X := fun j m x ↦ x m j) (ν := ν.law)
    (fun j m ↦ (measurable_pi_apply j).comp (measurable_pi_apply m))
    ((iIndepFun_stack ν).precomp (g := Prod.swap) Prod.swap_injective)
    (fun j m ↦ map_stack_apply ν m j) hν (A := fun x ↦ ucb1Arm (fun j m ↦ x m j))
    (fun x ↦ isUCB1Run_ucb1Arm _) (fun t ↦ (measurable_ucb1Arm t).comp hT)
    (i := i) (by rw [hsup]; exact sub_pos.2 hi) n
  rw [hsup] at hbound
  refine le_of_eq_of_le ?_ hbound
  calc ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν (ucb1Policy K) n
      = ∫ x, (pullCount i (detRun F x n) : ℝ) ∂P :=
        integral_canonicalLaw_eq_integral_detRun ν (ucb1Policy K) hF (fun _ ↦ rfl) n hm
    _ = ∫ x, (Nat.count (ucb1Arm (fun j m ↦ x m j) · = i) n : ℝ) ∂P := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        simp only [pullCount_detRun, hFdef, stackArm_historyArm]

/-- **Anytime regret bound for UCB1.** Let `K ≥ 1` and let `ν = (P_1, …, P_K)` be a stochastic
bandit whose reward laws give mass `1` to `[0, 1]`, with means `μ_1, …, μ_K`, largest mean
`μ* = max_j μ_j` and gaps `Δ_j = μ* - μ_j`. The policy UCB1 plays the arms `1, …, K` in this order
in its first `K` plays and then, after `t` plays, the least arm `j` maximizing
`x̄_j + √(2 ln t / n_j)`, where `n_j` is the number of plays of arm `j` so far and `x̄_j` the mean
of their rewards. For every `n ≥ 0`, its regret after `n` plays in the canonical bandit model
satisfies `R_n ≤ 8 ∑_{i : μ_i < μ*} ln n / Δ_i + (1 + π² / 3) ∑_{j=1}^K Δ_j`, with `ln 0` read as
`0` for `n = 0`, where `R_0 = 0`. For `K = 1` every gap is `0` and the bound reads `R_n ≤ 0`.

The history of the canonical model has the law of the reward-stack model, in which the rewards of
each arm are independent and identically distributed and independent across arms, as in the
source. The source states the bound for `K > 1` arms with reward distributions supported in
`[0, 1]`, after any number `n` of plays, with `ln n` defined for `n ≥ 1`. Its UCB1 plays each arm
once and then an arm maximizing the index, without fixing the order of the first plays or the
ties. The statement here takes `K ≥ 1` and every `n ≥ 0`, and fixes the order of the first plays
and the ties of UCB1, a case of the source's policy.

In Lean, the stochastic bandit is `ν : StochasticBandit K`, with the hypothesis that each reward
law `ν.law j` gives mass `1` to `[0, 1]`, and the canonical bandit model is `canonicalLaw`; its
law of the history is that of the reward-stack model by `map_snd_rewardStackLaw`. The means, the
largest mean and the regret are `ν.mean`, `ν.maxMean` and `regret`. UCB1 is `ucb1Policy K`, which
plays the arms in index order in its first `K` plays and breaks ties toward the least index, and
`log 0 = 0` in Lean. Arms are counted from `0`: the arm `j` above is the arm `j - 1` of `Fin K`. -/
theorem regret_ucb1Policy_le [NeZero K] (ν : StochasticBandit K)
    (hν : ∀ j, ∀ᵐ r ∂ν.law j, r ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    regret ν (ucb1Policy K) n ≤
      8 * ∑ i ∈ univ.filter (fun i ↦ ν.mean i < ν.maxMean), log n / (ν.maxMean - ν.mean i) +
        (1 + π ^ 2 / 3) * ∑ j, (ν.maxMean - ν.mean j) := by
  have hfin : ν.HasFiniteMeans := fun i ↦ (integrable_const (1 : ℝ)).mono'
    aestronglyMeasurable_id ((hν i).mono fun r hr ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hr.1], hr.2⟩)
  rw [regret_eq_sum_sub_mul_integral_pullCount ν _ hfin n, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : ν.mean i < ν.maxMean
  · simp only [hi, ↓reduceIte]
    have hΔ : 0 < ν.maxMean - ν.mean i := sub_pos.2 hi
    calc (ν.maxMean - ν.mean i) * ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν (ucb1Policy K) n
        ≤ (ν.maxMean - ν.mean i) * (8 * log n / (ν.maxMean - ν.mean i) ^ 2 + 1 + π ^ 2 / 3) :=
          mul_le_mul_of_nonneg_left (integral_pullCount_ucb1Policy_le ν hν hi n) hΔ.le
      _ = 8 * (log n / (ν.maxMean - ν.mean i)) + (1 + π ^ 2 / 3) * (ν.maxMean - ν.mean i) := by
          field_simp
          ring
  · have h0 : ν.maxMean - ν.mean i = 0 := by linarith [not_lt.1 hi, ν.mean_le_maxMean i]
    simp only [hi, ↓reduceIte, h0, zero_mul, mul_zero, add_zero, le_refl]

end Cslib.MachineLearning.UCB1
