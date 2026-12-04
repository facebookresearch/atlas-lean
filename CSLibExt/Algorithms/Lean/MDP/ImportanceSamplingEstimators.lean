/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary
public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Importance-sampling estimators for off-policy evaluation

Fix a Markov decision process `M : MDP S A ℝ` with finitely many states and actions and stochastic
transitions, whose `reward s a` is the mean reward `R(s, a)`, a discount `γ`, an initial
distribution `μ : PMF S` and a horizon `H`.

* `trajectoryLaw M hM μ π H` is the law of the states and actions
  `(s₁, a₁, …, s_H, a_H, s_{H+1})` of a stationary stochastic policy `π` from `s₁ ∼ μ`: the
  `μ`-average of the finite trajectory laws `HistoryPolicy.law` of `π`, read as a history-dependent
  policy (`StochasticPolicy.toHistoryPolicy`, which is `HistoryPolicy.ofStationary σ` for a
  deterministic `σ`: `toHistoryPolicy_ofDet`), along `History.pathEquiv`, which reads a history as
  its sequences of states and actions. Its masses are
  `μ(s₁) ∏_t π(a_t | s_t) P(s_{t+1} | s_t, a_t)` (`trajectoryLaw_toReal_apply`).
* `hStepValue M hM γ μ π H` is the `H`-step discounted value `v^{π,H} = 𝔼[∑_{t=1}^{H} γ^{t-1}
  R(s_t, a_t)]` under that law: the `μ`-average of `∑_{t<H} γ^t` times the expected stage rewards
  `HistoryPolicy.expectedReward` (`hStepValue_eq_sum_expectedReward`).
* An `OffPolicyEvaluation.Trajectory S A H` records states `s₁, …, s_{H+1}`, actions and real
  rewards, indexed from `0`. On it, `ratio π₁ π₀ τ t` is the per-step importance ratio
  `π₁(a | s) / π₀(a | s)` of a target policy `π₁` to a behavior policy `π₀` at the state and action
  of index `t`, and `cumRatio π₁ π₀ τ k` is the product `ρ_{1:k}` of the first `k` of them.
* `importanceSamplingEstimates M hM γ μ π₁ π₀ D` records, for a dataset `D` of `n ≥ 1`
  trajectories, the target `v^{π₁,H}` and the averages over `D` of the trajectory-wise
  (`trajectoryIS`), step-wise (`stepIS`), weighted trajectory-wise (`trajectoryWIS`) and weighted
  step-wise (`stepWIS`) importance-sampling estimates. These estimates are defined for
  trajectories with states and actions in any types.

Measures on trajectories as in the first main result below exist
(`OffPolicyEvaluation.exists_measure_trajectory`: rewards equal to their means).

Divisions follow the convention `x / 0 = 0`: a ratio is `0` where `π₀(a | s) = 0`, which never
happens for a soft behavior policy, and a weighted term is `0` where the average cumulative ratio
`w_t` it divides by is `0`.

## Main results

* `OffPolicyEvaluation.integral_discountedReturn_eq_hStepValue`: for every measure on trajectories
  whose states and actions have the trajectory law `(μ, π)` and whose rewards `r_t` are integrable
  with conditional means `R(s_t, a_t)` given `(s_t, a_t)`, the expected discounted return
  `𝔼[∑_{t=1}^{H} γ^{t-1} r_t]` is `v^{π,H}`.
* `OffPolicyEvaluation.stepIS_recursion`: the step-wise estimate is the value with `H` remaining
  steps of the backward recursion `V⁰ = 0`, `V^{H+1-t} = ρ_t (r_t + γ V^{H-t})`, and unrolling the
  recursion gives the reward at step `t` the weight `γ^{t-1} ρ_{1:t}`.

## References

* N. Jiang and L. Li, *Doubly Robust Off-policy Value Evaluation for Reinforcement Learning*,
  ICML 2016, PMLR 48:652–661, [arXiv:1511.03722v3](https://arxiv.org/abs/1511.03722v3), §3.1,
  Eq. (1), §3.2.2, Eqs. (4)–(7), and §4.1, Eq. (9).
* D. Precup, R. S. Sutton and S. Singh, *Eligibility Traces for Off-Policy Policy Evaluation*,
  ICML 2000, §2 (soft behavior policies), §3 and §4.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

universe u

namespace StochasticPolicy

variable {S A : Type u} [Fintype A]

-- The stationary stochastic policy `π` read as a history-dependent policy: after a history ending
-- in the state `s` it draws its action from `π(· | s)`. Every action is available.
noncomputable def toHistoryPolicy (π : StochasticPolicy S A) :
    HistoryPolicy (fun _ : S => (Set.univ : Set A)) where
  actionLaw t h := PMF.ofFintype (fun a => ENNReal.ofReal (π.prob (History.last t h) a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => π.prob_nonneg _ a, π.sum_prob,
      ENNReal.ofReal_one])
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

-- Its action masses are those of `π` at the last state of the history.
theorem toHistoryPolicy_actionLaw_toReal (π : StochasticPolicy S A) (t : ℕ) (h : History S A t)
    (a : A) : (π.toHistoryPolicy.actionLaw t h a).toReal = π.prob (History.last t h) a := by
  simp only [toHistoryPolicy, PMF.ofFintype_apply, ENNReal.toReal_ofReal (π.prob_nonneg _ a)]

-- The Dirac policy of a deterministic policy `σ` reads as the history-dependent policy
-- `HistoryPolicy.ofStationary σ`.
theorem toHistoryPolicy_ofDet (σ : S → A) :
    (ofDet σ).toHistoryPolicy = HistoryPolicy.ofStationary σ := by
  classical
  unfold toHistoryPolicy HistoryPolicy.ofStationary
  congr 1
  funext t h
  refine PMF.ext fun a => ?_
  rw [PMF.ofFintype_apply, ofDet_prob, PMF.pure_apply]
  split_ifs <;> simp

end StochasticPolicy

section TrajectoryLaw

variable {S A : Type u}

variable [Fintype S] [Fintype A] [DecidableEq S]

-- The trajectory law of `π` from `s₀`, at the history of a sequence of states and actions.
private theorem law_pathEquiv_toReal (M : MDP S A ℝ) (hM : M.Stochastic)
    (π : StochasticPolicy S A) (s₀ : S) : ∀ (H : ℕ) (p : (Fin (H + 1) → S) × (Fin H → A)),
    (HistoryPolicy.law M hM π.toHistoryPolicy s₀ H (History.pathEquiv S A H p)).toReal =
      (Pi.single s₀ 1 : S → ℝ) (p.1 0) * ∏ t : Fin H,
        π.prob (p.1 t.castSucc) (p.2 t) * M.prob (p.1 t.castSucc) (p.2 t) (p.1 t.succ)
  | 0, p => by
    rw [HistoryPolicy.law_toReal_apply]
    simp only [HistoryPolicy.weight, HistoryPolicy.factors, List.prod_nil, mul_one,
      Finset.univ_eq_empty, Finset.prod_empty, Pi.single_apply]
    rfl
  | H + 1, p => by
    rw [History.pathEquiv_succ, HistoryPolicy.law_toReal_apply_succ,
      law_pathEquiv_toReal M hM π s₀ H, StochasticPolicy.toHistoryPolicy_actionLaw_toReal,
      History.last_pathEquiv, Fin.prod_univ_castSucc]
    rw [show (Fin.init p.1, Fin.init p.2).1 0 = p.1 0 from rfl]
    simp only [Fin.init, Fin.succ_castSucc, Fin.succ_last]
    ring

/-- **Trajectory law of a stationary stochastic policy.** Let $M$ be a Markov decision process with
finitely many states $S$ and actions $A$ and transition probabilities $P(s' \mid s, a)$ that are
nonnegative and sum to $1$ over $s'$, let $\mu$ be a probability mass function on $S$, let $\pi$ be
a stationary stochastic policy and let $H \in \mathbb{N}$. The trajectory law $(\mu, \pi)$ is the
law of the states and actions $(s_1, a_1, \ldots, s_H, a_H, s_{H+1})$ when $s_1 \sim \mu$ and, for
$t = 1, \ldots, H$, $a_t \sim \pi(\cdot \mid s_t)$ and $s_{t+1} \sim P(\cdot \mid s_t, a_t)$: the
average against $\mu$, over the initial state, of the finite trajectory laws of $\pi$ read as a
history-dependent policy that draws its action from $\pi(\cdot \mid s)$ after any history ending in
a state $s$, with a history read as its sequences of states and of actions. Steps are indexed from
$0$: a point of the law is a pair of a sequence of $H + 1$ states and a sequence of $H$ actions.

Source: N. Jiang and L. Li, *Doubly Robust Off-policy Value Evaluation for Reinforcement
Learning*, ICML 2016, arXiv:1511.03722v3, §3.1. -/
noncomputable def trajectoryLaw (M : MDP S A ℝ) (hM : M.Stochastic) (μ : PMF S)
    (π : StochasticPolicy S A) (H : ℕ) : PMF ((Fin (H + 1) → S) × (Fin H → A)) :=
  μ.bind fun s₀ =>
    (HistoryPolicy.law M hM π.toHistoryPolicy s₀ H).map (History.pathEquiv S A H).symm

-- The mass of a sequence: the `μ`-average of the masses of its history under the trajectory laws
-- of `π` from each initial state.
theorem trajectoryLaw_toReal_eq_sum (M : MDP S A ℝ) (hM : M.Stochastic) (μ : PMF S)
    (π : StochasticPolicy S A) (H : ℕ) (p : (Fin (H + 1) → S) × (Fin H → A)) :
    (trajectoryLaw M hM μ π H p).toReal = ∑ s₀, (μ s₀).toReal *
      (HistoryPolicy.law M hM π.toHistoryPolicy s₀ H (History.pathEquiv S A H p)).toReal := by
  have hmap (s₀ : S) : ((HistoryPolicy.law M hM π.toHistoryPolicy s₀ H).map
      (History.pathEquiv S A H).symm) p =
        HistoryPolicy.law M hM π.toHistoryPolicy s₀ H (History.pathEquiv S A H p) := by
    rw [PMF.map_apply, tsum_eq_single (History.pathEquiv S A H p)]
    · simp
    · intro h hh
      have hp : p ≠ (History.pathEquiv S A H).symm h := fun hp =>
        hh (by rw [hp, Equiv.apply_symm_apply])
      simp [hp]
  rw [trajectoryLaw, PMF.bind_apply, tsum_fintype (L := .unconditional _)]
  simp only [hmap]
  rw [ENNReal.toReal_sum fun s₀ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)]
  simp only [ENNReal.toReal_mul]

-- The mass of a sequence: `μ(s₁) ∏_t π(a_t | s_t) P(s_{t+1} | s_t, a_t)`.
theorem trajectoryLaw_toReal_apply (M : MDP S A ℝ) (hM : M.Stochastic) (μ : PMF S)
    (π : StochasticPolicy S A) (H : ℕ) (p : (Fin (H + 1) → S) × (Fin H → A)) :
    (trajectoryLaw M hM μ π H p).toReal = (μ (p.1 0)).toReal * ∏ t : Fin H,
      π.prob (p.1 t.castSucc) (p.2 t) * M.prob (p.1 t.castSucc) (p.2 t) (p.1 t.succ) := by
  simp only [trajectoryLaw_toReal_eq_sum, law_pathEquiv_toReal, ← mul_assoc, Pi.single_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq Finset.univ (p.1 0)]
  simp

-- Forgetting the last action and state: integrating a function of the first `H + 1` states and
-- `H` actions against the trajectory law with horizon `H + 1` is integrating it against the law
-- with horizon `H`.
private theorem sum_trajectoryLaw_succ_mul_init (M : MDP S A ℝ) (hM : M.Stochastic) (μ : PMF S)
    (π : StochasticPolicy S A) (H : ℕ) (F : (Fin (H + 1) → S) × (Fin H → A) → ℝ) :
    ∑ p, (trajectoryLaw M hM μ π (H + 1) p).toReal * F (Fin.init p.1, Fin.init p.2) =
      ∑ q, (trajectoryLaw M hM μ π H q).toReal * F q := by
  have key (s₀ : S) :
      ∑ p : (Fin (H + 1 + 1) → S) × (Fin (H + 1) → A),
          (HistoryPolicy.law M hM π.toHistoryPolicy s₀ (H + 1)
            (History.pathEquiv S A (H + 1) p)).toReal * F (Fin.init p.1, Fin.init p.2) =
        ∑ q, (HistoryPolicy.law M hM π.toHistoryPolicy s₀ H
            (History.pathEquiv S A H q)).toReal * F q := by
    rw [Fintype.sum_equiv (κ := History S A H × (A × S)) (History.pathEquiv S A (H + 1)) _
      (fun h => (HistoryPolicy.law M hM π.toHistoryPolicy s₀ (H + 1) h).toReal *
        F ((History.pathEquiv S A H).symm h.1))
      fun p => congrArg (fun x => (HistoryPolicy.law M hM π.toHistoryPolicy s₀ (H + 1)
        (History.pathEquiv S A (H + 1) p)).toReal * F x)
          ((History.pathEquiv S A H).symm_apply_apply (Fin.init p.1, Fin.init p.2)).symm,
      Fintype.sum_prod_type]
    simp only [← Finset.sum_mul, HistoryPolicy.sum_law_succ_toReal]
    exact Fintype.sum_equiv (History.pathEquiv S A H).symm _ _ fun x => by simp
  simp only [trajectoryLaw_toReal_eq_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, key]
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

-- The expected reward at the last of `H + 1` steps under the trajectory law is the `μ`-average of
-- the expected stage rewards `HistoryPolicy.expectedReward` at stage `H`.
private theorem sum_trajectoryLaw_mul_reward_last (M : MDP S A ℝ) (hM : M.Stochastic)
    (μ : PMF S) (π : StochasticPolicy S A) (H : ℕ) :
    ∑ p, (trajectoryLaw M hM μ π (H + 1) p).toReal *
        M.reward (p.1 (Fin.last H).castSucc) (p.2 (Fin.last H)) =
      ∑ s₀, (μ s₀).toReal * HistoryPolicy.expectedReward M hM π.toHistoryPolicy s₀ H := by
  have key (s₀ : S) :
      ∑ p : (Fin (H + 1 + 1) → S) × (Fin (H + 1) → A),
          (HistoryPolicy.law M hM π.toHistoryPolicy s₀ (H + 1)
            (History.pathEquiv S A (H + 1) p)).toReal *
            M.reward (p.1 (Fin.last H).castSucc) (p.2 (Fin.last H)) =
        HistoryPolicy.expectedReward M hM π.toHistoryPolicy s₀ H :=
    Fintype.sum_equiv (κ := History S A H × (A × S)) (History.pathEquiv S A (H + 1)) _ _
      fun p => congrArg (fun x => (HistoryPolicy.law M hM π.toHistoryPolicy s₀ (H + 1)
        (History.pathEquiv S A (H + 1) p)).toReal * M.reward x (p.2 (Fin.last H)))
          (History.last_pathEquiv H (Fin.init p.1, Fin.init p.2)).symm
  simp only [trajectoryLaw_toReal_eq_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, key]

/-- **H-step discounted value of a stationary stochastic policy.** Let $M$ be a Markov decision
process with finitely many states $S$ and actions $A$, mean rewards $R(s, a) \in \mathbb{R}$ and
transition probabilities $P(s' \mid s, a)$ that are nonnegative and sum to $1$ over $s'$, let
$\gamma \in \mathbb{R}$, let $\mu$ be a probability mass function on $S$, let $\pi$ be a stationary
stochastic policy and let $H \in \mathbb{N}$. The $H$-step value of $\pi$ is

$$
v^{\pi, H} = \mathbb{E}\Big[\sum_{t=1}^{H} \gamma^{t-1} R(s_t, a_t)\Big],
$$

the expectation being under the trajectory law $(\mu, \pi)$ of the states and actions
$(s_1, a_1, \ldots, s_H, a_H, s_{H+1})$, where $s_1 \sim \mu$, $a_t \sim \pi(\cdot \mid s_t)$ and
$s_{t+1} \sim P(\cdot \mid s_t, a_t)$.

Source: N. Jiang and L. Li, *Doubly Robust Off-policy Value Evaluation for Reinforcement
Learning*, ICML 2016, arXiv:1511.03722v3, §3.1, Eq. (1), which takes $\gamma \in [0, 1]$ and
writes the value as $\mathbb{E}_{\tau \sim (\mu, \pi)}\big[\sum_{t=1}^{H} \gamma^{t-1} r_t\big]$ for
rewards $r_t$ with conditional mean $R(s_t, a_t)$ given $(s_t, a_t)$. -/
noncomputable def hStepValue (M : MDP S A ℝ) (hM : M.Stochastic) (γ : ℝ) (μ : PMF S)
    (π : StochasticPolicy S A) (H : ℕ) : ℝ :=
  ∑ p, (trajectoryLaw M hM μ π H p).toReal *
    ∑ t : Fin H, γ ^ (t : ℕ) * M.reward (p.1 t.castSucc) (p.2 t)

-- The `H`-step value is the `μ`-average of the discounted sum of the expected stage rewards
-- `HistoryPolicy.expectedReward` of `π` read as a history-dependent policy.
theorem hStepValue_eq_sum_expectedReward (M : MDP S A ℝ) (hM : M.Stochastic) (γ : ℝ) (μ : PMF S)
    (π : StochasticPolicy S A) (H : ℕ) :
    hStepValue M hM γ μ π H = ∑ s₀, (μ s₀).toReal * ∑ t ∈ Finset.range H,
      γ ^ t * HistoryPolicy.expectedReward M hM π.toHistoryPolicy s₀ t := by
  induction H with
  | zero => simp [hStepValue]
  | succ H ih =>
    have hsplit (p : (Fin (H + 1 + 1) → S) × (Fin (H + 1) → A)) :
        ∑ t : Fin (H + 1), γ ^ (t : ℕ) * M.reward (p.1 t.castSucc) (p.2 t) =
          (∑ t : Fin H, γ ^ (t : ℕ) * M.reward ((Fin.init p.1) t.castSucc) (Fin.init p.2 t)) +
            γ ^ H * M.reward (p.1 (Fin.last H).castSucc) (p.2 (Fin.last H)) := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.init]
    have hinit := sum_trajectoryLaw_succ_mul_init M hM μ π H
      (fun q => ∑ t : Fin H, γ ^ (t : ℕ) * M.reward (q.1 t.castSucc) (q.2 t))
    dsimp only at hinit
    calc hStepValue M hM γ μ π (H + 1)
        = hStepValue M hM γ μ π H + γ ^ H * ∑ s₀, (μ s₀).toReal *
            HistoryPolicy.expectedReward M hM π.toHistoryPolicy s₀ H := by
          rw [hStepValue, hStepValue, ← hinit, ← sum_trajectoryLaw_mul_reward_last,
            Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hsplit]
          ring
      _ = _ := by
          rw [ih, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s₀ _ => ?_
          rw [Finset.sum_range_succ]
          ring

end TrajectoryLaw

namespace OffPolicyEvaluation

/-- **Trajectory of a Markov decision process over a finite horizon.** For a type $S$ of states, a
type $A$ of actions and a horizon $H \in \mathbb{N}$, a trajectory
$\tau = (s_1, a_1, r_1, \ldots, s_H, a_H, r_H, s_{H+1})$ consists of states
$s_1, \ldots, s_{H+1} \in S$, actions $a_1, \ldots, a_H \in A$ and real rewards
$r_1, \ldots, r_H$. Steps are indexed from $0$: `state t` is $s_{t+1}$ for $t \le H$, and
`action t` and `reward t` are $a_{t+1}$ and $r_{t+1}$ for $t < H$.

Source: N. Jiang and L. Li, *Doubly Robust Off-policy Value Evaluation for Reinforcement
Learning*, ICML 2016, arXiv:1511.03722v3, §3.1. -/
structure Trajectory (S A : Type u) (H : ℕ) where
  /-- The states: `state t` is the state at step `t + 1`. -/
  state : Fin (H + 1) → S
  /-- The actions: `action t` is the action at step `t + 1`. -/
  action : Fin H → A
  /-- The rewards: `reward t` is the reward at step `t + 1`. -/
  reward : Fin H → ℝ

variable {S A : Type u} {H n : ℕ}

-- The per-step importance ratio `π₁(a | s) / π₀(a | s)` at the state `s` and action `a` of index
-- `t`, that is `ρ_{t+1}`; it is `0` where `π₀(a | s) = 0`.
noncomputable def ratio (π₁ π₀ : StochasticPolicy S A) (τ : Trajectory S A H) (t : Fin H) : ℝ :=
  π₁.prob (τ.state t.castSucc) (τ.action t) / π₀.prob (τ.state t.castSucc) (τ.action t)

-- The cumulative ratio `ρ_{1:k}`: the product of the first `k` per-step ratios, all of them when
-- `k ≥ H`.
noncomputable def cumRatio (π₁ π₀ : StochasticPolicy S A) (τ : Trajectory S A H) (k : ℕ) : ℝ :=
  ∏ t : Fin H with t.val < k, ratio π₁ π₀ τ t

-- `ρ_{1:0} = 1`.
theorem cumRatio_zero (π₁ π₀ : StochasticPolicy S A) (τ : Trajectory S A H) :
    cumRatio π₁ π₀ τ 0 = 1 := by
  simp [cumRatio]

-- `ρ_{1:k+1} = ρ_{1:k} ρ_{k+1}` for `k < H`.
theorem cumRatio_succ (π₁ π₀ : StochasticPolicy S A) (τ : Trajectory S A H) {k : ℕ}
    (hk : k < H) : cumRatio π₁ π₀ τ (k + 1) = cumRatio π₁ π₀ τ k * ratio π₁ π₀ τ ⟨k, hk⟩ := by
  have h : (Finset.univ.filter fun t : Fin H => t.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun t : Fin H => t.val < k) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [cumRatio, cumRatio, h, Finset.prod_insert (by simp), mul_comm]

-- The discounted return `∑_{t=1}^H γ^{t-1} r_t`.
def discountedReturn (γ : ℝ) (τ : Trajectory S A H) : ℝ :=
  ∑ t : Fin H, γ ^ (t : ℕ) * τ.reward t

-- The trajectory-wise importance-sampling estimate `ρ_{1:H} ∑_{t=1}^H γ^{t-1} r_t`.
noncomputable def trajectoryIS (γ : ℝ) (π₁ π₀ : StochasticPolicy S A) (τ : Trajectory S A H) :
    ℝ :=
  cumRatio π₁ π₀ τ H * discountedReturn γ τ

-- The step-wise importance-sampling estimate `∑_{t=1}^H γ^{t-1} ρ_{1:t} r_t`.
noncomputable def stepIS (γ : ℝ) (π₁ π₀ : StochasticPolicy S A) (τ : Trajectory S A H) : ℝ :=
  ∑ t : Fin H, γ ^ (t : ℕ) * cumRatio π₁ π₀ τ (t + 1) * τ.reward t

-- The average `w_k = (1 / n) ∑_i ρ^{(i)}_{1:k}` of the cumulative ratios of the trajectories of
-- the dataset `D`.
noncomputable def avgCumRatio (π₁ π₀ : StochasticPolicy S A) (D : Fin n → Trajectory S A H)
    (k : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, cumRatio π₁ π₀ (D i) k

-- The weighted trajectory-wise estimate `(ρ_{1:H} / w_H) ∑_{t=1}^H γ^{t-1} r_t` of the `i`-th
-- trajectory of `D`.
noncomputable def trajectoryWIS (γ : ℝ) (π₁ π₀ : StochasticPolicy S A)
    (D : Fin n → Trajectory S A H) (i : Fin n) : ℝ :=
  cumRatio π₁ π₀ (D i) H / avgCumRatio π₁ π₀ D H * discountedReturn γ (D i)

-- The weighted step-wise estimate `∑_{t=1}^H γ^{t-1} (ρ_{1:t} / w_t) r_t` of the `i`-th
-- trajectory of `D`.
noncomputable def stepWIS (γ : ℝ) (π₁ π₀ : StochasticPolicy S A) (D : Fin n → Trajectory S A H)
    (i : Fin n) : ℝ :=
  ∑ t : Fin H, γ ^ (t : ℕ) * (cumRatio π₁ π₀ (D i) (t + 1) / avgCumRatio π₁ π₀ D (t + 1)) *
    (D i).reward t

-- The record of the target value and the four importance-sampling estimates of one dataset. It
-- constrains nothing; `importanceSamplingEstimates` defines its entries. It is left without a
-- docstring on purpose, so that `importanceSamplingEstimates` is the one documented definition
-- that states the page.
structure Estimates where
  /-- The target value `v^{π₁,H}`. -/
  value : ℝ
  /-- The average over the dataset of the trajectory-wise estimates. -/
  trajectoryWise : ℝ
  /-- The average over the dataset of the step-wise estimates. -/
  stepWise : ℝ
  /-- The average over the dataset of the weighted trajectory-wise estimates. -/
  weightedTrajectoryWise : ℝ
  /-- The average over the dataset of the weighted step-wise estimates. -/
  weightedStepWise : ℝ

/-- **Importance-sampling estimates of a target policy's value from behavior-policy data.** Let $M$
be a Markov decision process with finitely many states $S$ and actions $A$, mean rewards
$R(s, a) \in \mathbb{R}$ and transition probabilities $P(s' \mid s, a)$ that are nonnegative and sum
to $1$ over $s'$, let $\gamma \in \mathbb{R}$, let $\mu$ be a probability mass function on $S$, let
$\pi_1$ (the target policy) and $\pi_0$ (the behavior policy) be stationary stochastic policies, let
$H \in \mathbb{N}$, and let $D = (\tau^{(1)}, \ldots, \tau^{(n)})$ be a dataset of $n \ge 1$
trajectories, each of the form $(s_1, a_1, r_1, \ldots, s_H, a_H, r_H, s_{H+1})$. The target is
the $H$-step value of $\pi_1$ under its trajectory law (see `hStepValue`),
$v^{\pi_1, H} = \mathbb{E}_{(\mu, \pi_1)}[\sum_{t=1}^{H} \gamma^{t-1} R(s_t, a_t)]$. On a
trajectory, the per-step importance ratio is $\rho_t = \pi_1(a_t \mid s_t) / \pi_0(a_t \mid s_t)$
and the cumulative ratio is $\rho_{1:t} = \prod_{t'=1}^{t} \rho_{t'}$; on $\tau^{(i)}$ they are
$\rho^{(i)}_t$ and $\rho^{(i)}_{1:t}$, and $w_t = \frac{1}{n} \sum_{i=1}^{n} \rho^{(i)}_{1:t}$ is
their average. The trajectory-wise, step-wise, weighted trajectory-wise and weighted step-wise
importance-sampling estimates of a trajectory of $D$ are

$$
V_{\mathrm{IS}} = \rho_{1:H} \sum_{t=1}^{H} \gamma^{t-1} r_t, \qquad
V_{\mathrm{step\text{-}IS}} = \sum_{t=1}^{H} \gamma^{t-1} \rho_{1:t} \, r_t,
$$

$$
V_{\mathrm{WIS}} = \frac{\rho_{1:H}}{w_H} \sum_{t=1}^{H} \gamma^{t-1} r_t, \qquad
V_{\mathrm{step\text{-}WIS}} = \sum_{t=1}^{H} \gamma^{t-1} \frac{\rho_{1:t}}{w_t} \, r_t .
$$

The record holds $v^{\pi_1, H}$ and the averages over the $n$ trajectories of $D$ of these four
estimates. Divisions use the convention $x / 0 = 0$: a ratio is $0$ where
$\pi_0(a_t \mid s_t) = 0$, and a weighted term is $0$ where the average $w_t$ it divides by is $0$.

Source: N. Jiang and L. Li, *Doubly Robust Off-policy Value Evaluation for Reinforcement
Learning*, ICML 2016, arXiv:1511.03722v3, §3.1–3.2 (setting) and §3.2.2, Eqs. (4)–(7), with the
average over the dataset; D. Precup, R. S. Sutton and S. Singh, *Eligibility Traces for Off-Policy
Policy Evaluation*, ICML 2000, §2 (soft behavior policy), and §3, Eqs. (2)–(3), and §4, which give
the importance-sampling, weighted and per-decision estimators in their first-visit form for action
values. -/
noncomputable def importanceSamplingEstimates [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A ℝ) (hM : M.Stochastic) (γ : ℝ) (μ : PMF S) (π₁ π₀ : StochasticPolicy S A)
    [NeZero n] (D : Fin n → Trajectory S A H) : Estimates where
  value := hStepValue M hM γ μ π₁ H
  trajectoryWise := (n : ℝ)⁻¹ * ∑ i, trajectoryIS γ π₁ π₀ (D i)
  stepWise := (n : ℝ)⁻¹ * ∑ i, stepIS γ π₁ π₀ (D i)
  weightedTrajectoryWise := (n : ℝ)⁻¹ * ∑ i, trajectoryWIS γ π₁ π₀ D i
  weightedStepWise := (n : ℝ)⁻¹ * ∑ i, stepWIS γ π₁ π₀ D i

/-! ## The recursive form of the step-wise estimate -/

-- The unrolled step-wise recursion after `k` steps, `∑_{u ≥ k} γ^{u-k} (∏_{k ≤ t ≤ u} ρ_t) r_u`,
-- with indices from `0`.
private noncomputable def unrolled (γ : ℝ) (ρ r : Fin H → ℝ) (k : ℕ) : ℝ :=
  ∑ u : Fin H with k ≤ u.val, γ ^ (u.val - k) * (∏ t : Fin H with k ≤ t.val ∧ t ≤ u, ρ t) * r u

private theorem unrolled_of_le (γ : ℝ) (ρ r : Fin H → ℝ) {k : ℕ} (hk : H ≤ k) :
    unrolled γ ρ r k = 0 := by
  refine Finset.sum_eq_zero fun u hu => ?_
  have := u.isLt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  omega

-- One step of the recursion: the sum after `t` steps is `ρ_t (r_t + γ ·)` of the sum after
-- `t + 1` steps.
private theorem unrolled_step (γ : ℝ) (ρ r : Fin H → ℝ) (t : Fin H) :
    unrolled γ ρ r t = ρ t * (r t + γ * unrolled γ ρ r ((t : ℕ) + 1)) := by
  have hsplit : (Finset.univ.filter fun u : Fin H => (t : ℕ) ≤ u.val) =
      insert t (Finset.univ.filter fun u : Fin H => (t : ℕ) + 1 ≤ u.val) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : t ∉ Finset.univ.filter fun u : Fin H => (t : ℕ) + 1 ≤ u.val := by simp
  have hself : (Finset.univ.filter fun t' : Fin H => (t : ℕ) ≤ t'.val ∧ t' ≤ t) = {t} := by
    ext t'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      Fin.le_iff_val_le_val]
    omega
  have hprod (u : Fin H) (hu : (t : ℕ) + 1 ≤ u.val) :
      (Finset.univ.filter fun t' : Fin H => (t : ℕ) ≤ t'.val ∧ t' ≤ u) =
        insert t (Finset.univ.filter fun t' : Fin H => (t : ℕ) + 1 ≤ t'.val ∧ t' ≤ u) := by
    ext t'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
      Fin.le_iff_val_le_val]
    omega
  have hnot' (u : Fin H) : t ∉ Finset.univ.filter fun t' : Fin H => (t : ℕ) + 1 ≤ t'.val ∧ t' ≤ u :=
    by simp
  unfold unrolled
  rw [hsplit, Finset.sum_insert hnot, hself, Finset.prod_singleton, Nat.sub_self, pow_zero,
    one_mul, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rw [hprod u hu, Finset.prod_insert (hnot' u)]
  have hpow : γ ^ (u.val - t) = γ * γ ^ (u.val - (t + 1)) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hpow]
  ring

/-- **Recursive form of the step-wise importance-sampling estimate.** Let $\pi_1$ and $\pi_0$ be
stationary stochastic policies, let $\gamma \in \mathbb{R}$, and let
$\tau = (s_1, a_1, r_1, \ldots, s_H, a_H, r_H, s_{H+1})$ be a trajectory with per-step importance
ratios $\rho_t = \pi_1(a_t \mid s_t) / \pi_0(a_t \mid s_t)$, where $x / 0 = 0$, cumulative ratios
$\rho_{1:t} = \prod_{t'=1}^{t} \rho_{t'}$ and step-wise importance-sampling estimate
$V_{\mathrm{step\text{-}IS}} = \sum_{t=1}^{H} \gamma^{t-1} \rho_{1:t} \, r_t$. There are real
numbers $V^0, V^1, \ldots$ with $V^0 = 0$ and

$$
V^{H+1-t} = \rho_t \big(r_t + \gamma V^{H-t}\big) \qquad (t = 1, \ldots, H),
$$

and any such numbers satisfy $V^H = V_{\mathrm{step\text{-}IS}}$ and, for $k = 0, \ldots, H$,

$$
V^{H-k} = \sum_{u=k+1}^{H} \gamma^{u-k-1} \Big(\prod_{t'=k+1}^{u} \rho_{t'}\Big) r_u :
$$

unrolling the recursion multiplies the reward at step $t$ by $\gamma^{t-1} \rho_{1:t}$. The
statement indexes steps from $0$: step $t$ is index $t - 1$.

Source: N. Jiang and L. Li, *Doubly Robust Off-policy Value Evaluation for Reinforcement
Learning*, ICML 2016, arXiv:1511.03722v3, §4.1, Eq. (9), which defines the numbers
$V^{H+1-t}_{\mathrm{step\text{-}IS}}$ by this recursion and states without proof that
$V^{H}_{\mathrm{step\text{-}IS}}$ is the step-wise estimate of §3.2.2, Eq. (5). The source does not
give the formula for $V^{H-k}$ with $k \ge 1$. -/
theorem stepIS_recursion (γ : ℝ) (π₁ π₀ : StochasticPolicy S A) (τ : Trajectory S A H) :
    (∃ V : ℕ → ℝ, V 0 = 0 ∧ ∀ t : Fin H,
      V (H - t) = ratio π₁ π₀ τ t * (τ.reward t + γ * V (H - ((t : ℕ) + 1)))) ∧
    ∀ V : ℕ → ℝ, V 0 = 0 →
      (∀ t : Fin H, V (H - t) = ratio π₁ π₀ τ t * (τ.reward t + γ * V (H - ((t : ℕ) + 1)))) →
      V H = stepIS γ π₁ π₀ τ ∧
      ∀ k ≤ H, V (H - k) = ∑ u : Fin H with k ≤ u.val,
        γ ^ (u.val - k) * (∏ t : Fin H with k ≤ t.val ∧ t ≤ u, ratio π₁ π₀ τ t) * τ.reward u := by
  set ρ := ratio π₁ π₀ τ
  set r := τ.reward
  refine ⟨⟨fun h => unrolled γ ρ r (H - h), ?_, fun t => ?_⟩, fun V h0 hrec => ?_⟩
  · simpa using unrolled_of_le γ ρ r le_rfl
  · have ht := t.isLt
    have h1 : H - (H - (t : ℕ)) = t := by omega
    have h2 : H - (H - ((t : ℕ) + 1)) = (t : ℕ) + 1 := by omega
    simp only [h1, h2]
    exact unrolled_step γ ρ r t
  have key : ∀ j k, k + j = H → V (H - k) = unrolled γ ρ r k := by
    intro j
    induction j with
    | zero =>
      intro k hk
      rw [show k = H by omega, Nat.sub_self, h0, unrolled_of_le γ ρ r le_rfl]
    | succ j ih =>
      intro k hk
      have hkH : k < H := by omega
      rw [hrec ⟨k, hkH⟩, ih (k + 1) (by omega), unrolled_step γ ρ r ⟨k, hkH⟩]
  have hall : ∀ k ≤ H, V (H - k) = unrolled γ ρ r k := fun k hk => key (H - k) k (by omega)
  refine ⟨?_, hall⟩
  have h := hall 0 (Nat.zero_le _)
  rw [Nat.sub_zero] at h
  rw [h]
  unfold unrolled stepIS cumRatio
  rw [Finset.filter_true_of_mem fun u _ => Nat.zero_le _]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hf : (Finset.univ.filter fun t : Fin H => 0 ≤ t.val ∧ t ≤ u) =
      Finset.univ.filter fun t : Fin H => t.val < u.val + 1 := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
    omega
  rw [Nat.sub_zero, hf]

/-! ## The value as an expected discounted return of random rewards -/

section Return

open MeasureTheory

namespace Trajectory

-- Trajectories carry the σ-algebra that their states, actions and rewards generate.
instance instMeasurableSpace [MeasurableSpace S] [MeasurableSpace A] :
    MeasurableSpace (Trajectory S A H) :=
  MeasurableSpace.comap (fun τ => (τ.state, τ.action, τ.reward)) inferInstance

variable [MeasurableSpace S] [MeasurableSpace A]

-- The states and actions of a trajectory depend measurably on it.
theorem measurable_path :
    Measurable fun τ : Trajectory S A H => (τ.state, τ.action) :=
  (measurable_fst.prodMk measurable_snd.fst).comp (comap_measurable _)

-- So does each reward.
theorem measurable_reward (t : Fin H) : Measurable fun τ : Trajectory S A H => τ.reward t :=
  (measurable_pi_apply t).comp (measurable_snd.snd.comp (comap_measurable _))

-- So does the state and action of each step.
theorem measurable_stateAction (t : Fin H) :
    Measurable fun τ : Trajectory S A H => (τ.state t.castSucc, τ.action t) :=
  ((measurable_pi_apply t.castSucc).prodMap (measurable_pi_apply t)).comp measurable_path

end Trajectory

variable [MeasurableSpace S] [MeasurableSpace A]

variable [Fintype S] [Fintype A] [DecidableEq S] [MeasurableSingletonClass S]
  [MeasurableSingletonClass A]

/-- **The H-step value is the expected discounted return of trajectories with random rewards.**
Let $M$ be a Markov decision process with finitely many states $S$ and actions $A$, mean rewards
$R(s, a) \in \mathbb{R}$ and transition probabilities $P(s' \mid s, a)$ that are nonnegative and sum
to $1$ over $s'$, with σ-algebras on $S$ and $A$ in which singletons are measurable; let
$\gamma \in \mathbb{R}$, let $\mu$ be a probability mass function on $S$, let $\pi$ be a stationary
stochastic policy and let $H \in \mathbb{N}$. Let $\nu$ be a measure on trajectories
$\tau = (s_1, a_1, r_1, \ldots, s_H, a_H, r_H, s_{H+1})$, with the σ-algebra generated by their
states, actions and rewards, under which the states and actions have
the trajectory law $(\mu, \pi)$, where $s_1 \sim \mu$, $a_t \sim \pi(\cdot \mid s_t)$ and
$s_{t+1} \sim P(\cdot \mid s_t, a_t)$, and under which each reward $r_t$ is integrable with
conditional mean $R(s_t, a_t)$ given $(s_t, a_t)$. Then

$$
\mathbb{E}_{\nu}\Big[\sum_{t=1}^{H} \gamma^{t-1} r_t\Big] = v^{\pi, H}
= \mathbb{E}_{(\mu, \pi)}\Big[\sum_{t=1}^{H} \gamma^{t-1} R(s_t, a_t)\Big].
$$

Source: N. Jiang and L. Li, *Doubly Robust Off-policy Value Evaluation for Reinforcement
Learning*, ICML 2016, arXiv:1511.03722v3, §3.1, Eq. (1), which defines $v^{\pi, H}$ as the left-hand
side for trajectories drawn from $(\mu, \pi)$, with $\gamma \in [0, 1]$. -/
theorem integral_discountedReturn_eq_hStepValue (M : MDP S A ℝ) (hM : M.Stochastic) (γ : ℝ)
    (μ : PMF S) (π : StochasticPolicy S A) (ν : Measure (Trajectory S A H))
    (hpath : ν.map (fun τ => (τ.state, τ.action)) = (trajectoryLaw M hM μ π H).toMeasure)
    (hint : ∀ t, Integrable (fun τ => τ.reward t) ν)
    (hmean : ∀ t : Fin H, ν[fun τ => τ.reward t |
      MeasurableSpace.comap (fun τ => (τ.state t.castSucc, τ.action t)) inferInstance] =ᵐ[ν]
        fun τ => M.reward (τ.state t.castSucc) (τ.action t)) :
    ∫ τ, discountedReturn γ τ ∂ν = hStepValue M hM γ μ π H := by
  have hprob : IsProbabilityMeasure ν := by
    constructor
    have h := congrArg (fun m : Measure ((Fin (H + 1) → S) × (Fin H → A)) => m Set.univ) hpath
    simp only [Measure.map_apply Trajectory.measurable_path MeasurableSet.univ, Set.preimage_univ,
      measure_univ] at h
    exact h
  have hreturn : ∫ τ, discountedReturn γ τ ∂ν = ∑ t : Fin H, γ ^ (t : ℕ) * ∫ τ, τ.reward t ∂ν := by
    unfold discountedReturn
    rw [integral_finsetSum _ fun t _ => (hint t).const_mul _]
    simp_rw [integral_const_mul]
  have hmeanInt (t : Fin H) :
      ∫ τ, τ.reward t ∂ν = ∫ τ, M.reward (τ.state t.castSucc) (τ.action t) ∂ν := by
    have hm := measurable_iff_comap_le.mp (Trajectory.measurable_stateAction (S := S) (A := A) t)
    rw [← integral_condExp hm]
    exact integral_congr_ae (hmean t)
  have hlaw (t : Fin H) : ∫ τ, M.reward (τ.state t.castSucc) (τ.action t) ∂ν =
      ∑ p, (trajectoryLaw M hM μ π H p).toReal * M.reward (p.1 t.castSucc) (p.2 t) := by
    have h := integral_map (μ := ν) Trajectory.measurable_path.aemeasurable
      (f := fun p : (Fin (H + 1) → S) × (Fin H → A) => M.reward (p.1 t.castSucc) (p.2 t))
      (Measurable.of_discrete.aestronglyMeasurable)
    rw [hpath, PMF.integral_eq_sum] at h
    rw [← h]
    simp only [smul_eq_mul]
  rw [hreturn, hStepValue]
  simp_rw [hmeanInt, hlaw, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  ring

-- Such measures exist: rewards equal to their means, on the trajectory law.
theorem exists_measure_trajectory (M : MDP S A ℝ) (hM : M.Stochastic) (μ : PMF S)
    (π : StochasticPolicy S A) : ∃ ν : Measure (Trajectory S A H),
      ν.map (fun τ => (τ.state, τ.action)) = (trajectoryLaw M hM μ π H).toMeasure ∧
      (∀ t, Integrable (fun τ => τ.reward t) ν) ∧
      ∀ t : Fin H, ν[fun τ => τ.reward t |
        MeasurableSpace.comap (fun τ => (τ.state t.castSucc, τ.action t)) inferInstance] =ᵐ[ν]
          fun τ => M.reward (τ.state t.castSucc) (τ.action t) := by
  let embed : (Fin (H + 1) → S) × (Fin H → A) → Trajectory S A H :=
    fun p => ⟨p.1, p.2, fun t => M.reward (p.1 t.castSucc) (p.2 t)⟩
  have hembed : Measurable embed := Measurable.of_discrete
  let ν := (trajectoryLaw M hM μ π H).toMeasure.map embed
  have hmeanR (t : Fin H) : Measurable fun τ : Trajectory S A H =>
      M.reward (τ.state t.castSucc) (τ.action t) :=
    (Measurable.of_discrete (f := fun q : S × A => M.reward q.1 q.2)).comp
      (Trajectory.measurable_stateAction t)
  have hintR (t : Fin H) : Integrable (fun τ : Trajectory S A H =>
      M.reward (τ.state t.castSucc) (τ.action t)) ν :=
    (integrable_map_measure (hmeanR t).aestronglyMeasurable hembed.aemeasurable).mpr
      Integrable.of_finite
  have hint (t : Fin H) : Integrable (fun τ : Trajectory S A H => τ.reward t) ν :=
    (integrable_map_measure (Trajectory.measurable_reward t).aestronglyMeasurable
      hembed.aemeasurable).mpr Integrable.of_finite
  refine ⟨ν, ?_, hint, fun t => ?_⟩
  · rw [Measure.map_map Trajectory.measurable_path hembed]
    exact Measure.map_id
  · have hm := measurable_iff_comap_le.mp (Trajectory.measurable_stateAction (S := S) (A := A) t)
    have hae : (fun τ : Trajectory S A H => τ.reward t) =ᵐ[ν]
        fun τ => M.reward (τ.state t.castSucc) (τ.action t) := by
      rw [Filter.EventuallyEq, ae_map_iff hembed.aemeasurable
        (measurableSet_eq_fun (Trajectory.measurable_reward t) (hmeanR t))]
      exact Filter.Eventually.of_forall fun p => rfl
    refine (condExp_congr_ae hae).trans (Filter.EventuallyEq.of_eq ?_)
    refine condExp_of_stronglyMeasurable hm ?_ (hintR t)
    exact ((Measurable.of_discrete (f := fun q : S × A => M.reward q.1 q.2)).comp
      (comap_measurable _)).stronglyMeasurable

end Return

end OffPolicyEvaluation

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
