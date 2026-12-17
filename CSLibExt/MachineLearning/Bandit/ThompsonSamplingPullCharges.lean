/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.ThompsonSamplingPosterior
public import CSLibExt.MachineLearning.Bandit.RewardStackRounds
public import CSLibExt.MachineLearning.Bandit.RewardStackCanonicalLaw
public import MathlibExt.Probability.Distributions.BinomialEventCount

/-!
# Counting charges at adaptive Bernoulli pulls

For any stochastic bandit environment and any policy in the canonical bandit model: nonnegative
costs of the history weighted by the conditional chance of playing an arm sum to the expected
costs at the rounds where the arm is played, and costs depending on the pull and success counts
of an arm, charged at its plays, are bounded by the same costs at binomial success counts of fixed
sample sizes. A success is a reward exactly equal to `1`; other rewards need not be binary. The
Bernoulli bandit and its success probabilities are those of
`CSLibExt.MachineLearning.Bandit.ThompsonSamplingPosterior`.

## Main statements

* `sum_lintegral_policy_weight_eq_selected`: predictable costs and costs at plays.
* `sum_lintegral_success_cost_le_binomial`: costs at plays bounded by fixed-count binomial costs.
* `lintegral_pullCount_eq_sum_policy_singleton`: the expected pull count as a sum of conditional
  chances.

## References

* S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5),
  2017, DOI 10.1145/3088510; corrected author copy
  http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, §1.2 (p. A:4), §2.1 equations (2)
  (p. A:8), (3) and (4) (p. A:9), and the proof of Lemma 2.11 (p. A:10).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ} (ν : StochasticBandit k) (π : Policy k)

/-- **Predictable costs on plays of one arm.** Fix a stochastic bandit environment $\nu$, a policy
$\pi$, a horizon $T$, an arm $i$, and measurable costs $w_t \ge 0$, possibly infinite, of the
history $H_t$ of the first $t$ rounds, for $t < T$. Under the canonical laws of $\nu$ and $\pi$,

$$\sum_{t < T} \mathbb{E}\big[w_t(H_t)\, \pi_t(\{i\} \mid H_t)\big] =
\mathbb{E}\Big[\sum_{t < T} \mathbf{1}[A_{t+1} = i]\, w_t(H_t)\Big],$$

where $\pi_t(\cdot \mid H_t)$ is the law of the arm $A_{t+1}$ chosen in round $t + 1$, each
expectation on the left is under the canonical law of $t$ rounds and the one on the right under
the canonical law of $T$ rounds.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, §2.1,
equation (3) (p. A:9) (posterior odds of the optimal arm as costs fixed given the past, for
Thompson Sampling); the source does not state the identity for general policies and costs. -/
theorem sum_lintegral_policy_weight_eq_selected {T : ℕ} (i : Fin k)
    (w : (t : Fin T) → History k t → ℝ≥0∞) (hw : ∀ t, Measurable (w t)) :
    (∑ t : Fin T, ∫⁻ h, w t h * (π.kernel t h) {i} ∂canonicalLaw ν π t) =
      ∫⁻ h, ∑ t : Fin T, if (h t).1 = i then w t (Fin.take t t.isLt.le h) else 0
        ∂canonicalLaw ν π T := by
  have hm (t : Fin T) : Measurable fun h : History k T ↦
      if (h t).1 = i then w t (Fin.take t t.isLt.le h) else 0 :=
    Measurable.ite ((measurable_pi_apply t).fst (measurableSet_singleton i))
      ((hw t).comp (History.measurable_take _ _)) measurable_const
  rw [lintegral_finsetSum _ fun t _ ↦ hm t]
  refine sum_congr rfl fun t _ ↦ ?_
  let f (p : History k t × Fin k) := if p.2 = i then w t p.1 else 0
  have hf : Measurable f := Measurable.ite (measurable_snd (measurableSet_singleton i))
    ((hw t).comp measurable_fst) measurable_const
  have hmap := lintegral_map (μ := canonicalLaw ν π T) hf (History.measurable_take_action t)
  rw [map_take_action_canonicalLaw, Measure.lintegral_compProd hf] at hmap
  refine Eq.trans ?_ hmap
  refine lintegral_congr fun h ↦ ?_
  change w t h * (π.kernel t h) {i} = ∫⁻ a, (if a = i then w t h else 0) ∂π.kernel t h
  have hfun : (fun a : Fin k ↦ if a = i then w t h else 0) =
      ({i} : Set (Fin k)).indicator (fun _ ↦ w t h) := by ext a; simp [Set.indicator_apply]
  rw [hfun, lintegral_indicator (measurableSet_singleton i), lintegral_const,
    Measure.restrict_apply_univ]

private noncomputable def stackSuccess {k : ℕ} (i : Fin k) (n : ℕ) (x : ℕ → Fin k → ℝ) : ℕ :=
  ∑ j ∈ range n, if x j i = 1 then 1 else 0

private lemma measurable_stackSuccess (i : Fin k) (n : ℕ) : Measurable (stackSuccess i n) := by
  apply Finset.measurable_sum
  intro j _
  have hj : Measurable fun x : ℕ → Fin k → ℝ ↦ x j i :=
    (measurable_pi_apply i).comp (measurable_pi_apply j)
  exact Measurable.ite (hj (measurableSet_singleton (1 : ℝ))) measurable_const measurable_const

private lemma ae_stackSuccess_eq (i : Fin k) (n : ℕ) :
    ∀ᵐ p ∂rewardStackLaw ν π n, successCount i p.2 = stackSuccess i (pullCount i p.2) p.1 := by
  induction n with
  | zero => exact ae_of_all _ fun _ ↦ by simp [successCount, pullCount, stackSuccess]
  | succ n ih =>
    have hF : Measurable (fun p : (ℕ → Fin k → ℝ) × ℕ ↦ stackSuccess i p.2 p.1) :=
      measurable_from_prod_countable_left fun m ↦ measurable_stackSuccess i m
    have hS : MeasurableSet {p : (ℕ → Fin k → ℝ) × History k (n + 1) |
        successCount i p.2 = stackSuccess i (pullCount i p.2) p.1} :=
      measurableSet_eq_fun ((measurable_successCount i).comp measurable_snd)
        (hF.comp (measurable_fst.prodMk ((measurable_pullCount i).comp measurable_snd)))
    rw [rewardStackLaw_succ, ae_map_iff (measurable_step n).aemeasurable hS]
    rw [← Measure.fst_compProd (rewardStackLaw ν π n)
      (Kernel.prodMkLeft (ℕ → Fin k → ℝ) (π.kernel n)), Measure.fst] at ih
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable ih] with q hq
    have hs (a : Fin k) (r : ℝ) :
        successCount i (Fin.snoc q.1.2 (a, r) : History k (n + 1)) =
          successCount i q.1.2 + if a = i ∧ r = 1 then 1 else 0 := by
      simp only [successCount, card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hs, pullCount_snoc, hq]
    by_cases ha : q.2 = i
    · simp only [ha, true_and, ↓reduceIte, stackSuccess, sum_range_succ]
    · simp [ha]

private lemma hasLaw_stackSuccess (i : Fin k) (p : unitInterval) (hp : (ν.law i).real {1} = p)
    (n : ℕ) : HasLaw (stackSuccess i n) (binomial n p)
      (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) := by
  let P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law
  let X (j : Fin n) (x : ℕ → Fin k → ℝ) := x j i
  let E (j : Fin n) := (X j) ⁻¹' {(1 : ℝ)}
  have hX (j : Fin n) : Measurable (X j) := (measurable_pi_apply i).comp (measurable_pi_apply j.val)
  have hE (j : Fin n) : MeasurableSet (E j) := hX j (measurableSet_singleton _)
  have hind : iIndepFun X P := (iIndepFun_stack ν).precomp (g := fun j : Fin n ↦ (j.val, i))
    (fun _ _ h ↦ Fin.ext (Prod.mk.inj h).1)
  have hi : iIndepSet E P := by
    apply (iIndepSet_iff_meas_biInter hE).2
    intro s
    apply hind.meas_biInter
    exact fun _ _ ↦ ⟨{1}, measurableSet_singleton _, rfl⟩
  have hprob (j : Fin n) : P.real (E j) = p := by
    change P.real (X j ⁻¹' {1}) = _
    rw [← map_measureReal_apply (hX j) (measurableSet_singleton _)]
    exact (congrArg (fun m : Measure ℝ ↦ m.real {1}) (map_stack_apply ν j i)).trans hp
  have he (x : ℕ → Fin k → ℝ) : {j | x ∈ E j}.ncard = stackSuccess i n x := by
    classical
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, card_filter, stackSuccess,
      ← Fin.sum_univ_eq_sum_range (fun j ↦ if x j i = 1 then 1 else 0)]
    rfl
  simpa only [he] using hi.hasLaw_ncard_binomial hE hprob

/-- **Adaptive pulls bounded by fixed-count binomial costs.** Fix a stochastic bandit environment
$\nu$, a policy $\pi$, a horizon $T$ and an arm $i$ whose reward law gives the reward $1$
probability $p \in [0, 1]$. For every cost $g(j, s) \in [0, \infty]$, under the canonical laws of
$\nu$ and $\pi$,

$$\sum_{t < T} \mathbb{E}\big[g(N_i(H_t), S_i(H_t))\, \pi_t(\{i\} \mid H_t)\big] \le
\sum_{j < T} \mathbb{E}\big[g(j, B_j)\big], \qquad B_j \sim \mathrm{Bin}(j, p),$$

where $H_t$ is the history of the first $t$ rounds, $N_i(H_t)$ the number of pulls of arm $i$ in
it, $S_i(H_t)$ the number of those pulls with reward exactly $1$, and $\pi_t(\cdot \mid H_t)$ the
law of the arm chosen in round $t + 1$. Other rewards need not be binary, and no stopping or
independence assumption about the pull counts is made.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, §2.1,
equations (3) and (4) (p. A:9) and the proof of Lemma 2.11 (p. A:10) (charging at the plays of an
arm, for Thompson Sampling with Bernoulli rewards); the source does not state the inequality for
general policies and costs. -/
theorem sum_lintegral_success_cost_le_binomial (T : ℕ) (i : Fin k) (p : unitInterval)
    (hp : (ν.law i).real {1} = p) (g : ℕ → ℕ → ℝ≥0∞) :
    (∑ t : Fin T, ∫⁻ h, g (pullCount i h) (successCount i h) * (π.kernel t h) {i}
      ∂canonicalLaw ν π t) ≤ ∑ j ∈ range T, ∫⁻ s, g j s ∂binomial j p := by
  let w (t : Fin T) (h : History k t) := g (pullCount i h) (successCount i h)
  have hw (t : Fin T) : Measurable (w t) :=
    (measurable_of_countable (fun q : ℕ × ℕ ↦ g q.1 q.2)).comp
      ((measurable_pullCount i).prodMk (measurable_successCount i))
  rw [sum_lintegral_policy_weight_eq_selected ν π i w hw]
  let F (h : History k T) :=
    ∑ t : Fin T, if (h t).1 = i then w t (Fin.take t t.isLt.le h) else 0
  let G (x : ℕ → Fin k → ℝ) := ∑ j ∈ range T, g j (stackSuccess i j x)
  have hF : Measurable F := Finset.measurable_sum _ fun t _ ↦
    Measurable.ite ((measurable_pi_apply t).fst (measurableSet_singleton i))
      ((hw t).comp (History.measurable_take _ _)) measurable_const
  have hgj (j : ℕ) : Measurable (fun x ↦ g j (stackSuccess i j x)) :=
    (measurable_of_countable _).comp (measurable_stackSuccess i j)
  have hG : Measurable G := Finset.measurable_sum _ fun j _ ↦ hgj j
  have hpfx (t : Fin T) : ∀ᵐ q ∂rewardStackLaw ν π T,
      successCount i (Fin.take t t.isLt.le q.2) =
        stackSuccess i (pullCount i (Fin.take t t.isLt.le q.2)) q.1 := by
    have h := ae_stackSuccess_eq ν π i t
    rw [← map_take_rewardStackLaw ν π t.isLt.le] at h
    exact ae_of_ae_map (measurable_id.prodMap (History.measurable_take _ _)).aemeasurable h
  have hle : ∀ᵐ q ∂rewardStackLaw ν π T, F q.2 ≤ G q.1 := by
    filter_upwards [ae_all_iff.2 hpfx] with q hq
    let N (t : Fin T) := pullCount i (Fin.take t t.isLt.le q.2)
    change (∑ t : Fin T, if (q.2 t).1 = i then g (N t) (successCount i _) else 0) ≤ _
    rw [← sum_filter]
    refine sum_le_sum_of_injOn N ?_ ?_ ?_ ?_
    · intro a ha b hb he
      by_contra hab
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact (pullCount_take_lt_pullCount_take q.2 (mem_filter.mp ha).2 hlt).ne he
      · exact (pullCount_take_lt_pullCount_take q.2 (mem_filter.mp hb).2 hlt).ne he.symm
    · intro j hj
      obtain ⟨t, _, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr ((pullCount_le i _).trans_lt t.isLt)
    · intro t _
      rw [hq t]
    · exact fun _ _ _ ↦ zero_le
  change (∫⁻ h, F h ∂canonicalLaw ν π T) ≤ _
  rw [← map_snd_rewardStackLaw ν π T, lintegral_map hF measurable_snd]
  refine (lintegral_mono_ae hle).trans_eq ?_
  rw [← lintegral_map hG measurable_fst, map_fst_rewardStackLaw]
  change (∫⁻ x, ∑ j ∈ range T, g j (stackSuccess i j x) ∂_) = _
  rw [lintegral_finsetSum _ fun j _ ↦ hgj j]
  refine sum_congr rfl fun j _ ↦ ?_
  exact (hasLaw_stackSuccess ν i p hp j).lintegral_comp (measurable_of_countable _).aemeasurable

/-- **Expected pull count as a sum of conditional chances.** Fix a stochastic bandit environment
$\nu$, a policy $\pi$, a horizon $T$ and an arm $i$. Under the canonical laws of $\nu$ and $\pi$,
the expected number of pulls of arm $i$ in $T$ rounds is

$$\mathbb{E}[N_i(T)] = \sum_{t < T} \mathbb{E}\big[\pi_t(\{i\} \mid H_t)\big],$$

where $\pi_t(\cdot \mid H_t)$ is the law of the arm chosen in round $t + 1$ after the history $H_t$
of the first $t$ rounds, each expectation on the right being under the canonical law of $t$
rounds; both sides are in $[0, \infty]$.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, §2.1,
equation (2) (p. A:8) (the expected number of plays of a suboptimal arm $i \ne 1$ as
$\sum_t \Pr(i(t) = i)$); the source does not state this form with the policy's conditional
chances, for general policies, or for every arm: those are proved here. -/
theorem lintegral_pullCount_eq_sum_policy_singleton {T : ℕ} (i : Fin k) :
    ∫⁻ h, (pullCount i h : ℝ≥0∞) ∂canonicalLaw ν π T =
      ∑ t : Fin T, ∫⁻ h, π.kernel t h {i} ∂canonicalLaw ν π t := by
  have h := sum_lintegral_policy_weight_eq_selected (T := T) ν π i (fun _ _ ↦ 1)
    (fun _ ↦ measurable_const)
  simp only [one_mul] at h
  rw [h]
  exact lintegral_congr fun h ↦ by
    rw [pullCount_eq_sum, Nat.cast_sum]
    apply sum_congr rfl
    intro t _
    by_cases ht : (h t).1 = i <;> simp [ht]

end Cslib.MachineLearning.Bandit
