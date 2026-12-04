/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicy
public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess

/-!
# Importance-sampling estimators for off-policy evaluation

Fix a finite Markov decision process `M : MDP S A ℝ` with stochastic transitions, whose
`reward s a` is the mean reward `R(s, a)`, a discount `γ`, an initial distribution `μ : PMF S` and
a horizon `H`.

* `StochasticPolicy.toHistoryPolicy π` reads a stationary stochastic policy as a history-dependent
  one, so that `HistoryPolicy.law` gives its finite trajectory laws, and `hStepValue M hM γ μ π H`
  is the `H`-step discounted value `v^{π,H} = ∑_{t=1}^{H} γ^{t-1} 𝔼[R(s_t, a_t)]` of `π` from
  `s₁ ∼ μ`.
* An `OffPolicyEvaluation.Trajectory S A H` records states `s₁, …, s_{H+1}`, actions and real
  rewards, indexed from `0`. On it, `ratio π₁ π₀ τ t` is the per-step importance ratio
  `π₁(a | s) / π₀(a | s)` of a target policy `π₁` to a behavior policy `π₀` at the state and action
  of index `t`, and `cumRatio π₁ π₀ τ k` is the product `ρ_{1:k}` of the first `k` of them.
* `importanceSamplingEstimates M hM γ μ π₁ π₀ D` records, for a dataset `D` of `n ≥ 1`
  trajectories, the target `v^{π₁,H}` and the averages over `D` of the trajectory-wise
  (`trajectoryIS`), step-wise (`stepIS`), weighted trajectory-wise (`trajectoryWIS`) and weighted
  step-wise (`stepWIS`) importance-sampling estimates.

The estimates need no finiteness: only the target value does. Divisions follow the convention
`x / 0 = 0`: a ratio is `0` where `π₀(a | s) = 0`, which never happens for a soft behavior policy,
and a weighted term is `0` where the average cumulative ratio `w_t` it divides by is `0`.

## Main results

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

end StochasticPolicy

section Value

variable {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S]

/-- **H-step discounted value of a stationary stochastic policy.** Let $M$ be a Markov decision
process with finitely many states $S$ and actions $A$, mean rewards $R(s, a) \in \mathbb{R}$ and
transition probabilities $P(s' \mid s, a)$ that are nonnegative and sum to $1$ over $s'$, let
$\gamma \in \mathbb{R}$, let $\mu$ be a probability mass function on $S$, let $\pi$ be a stationary
stochastic policy and let $H \in \mathbb{N}$. A trajectory drawn from $(\mu, \pi)$ has
$s_1 \sim \mu$ and, for $t = 1, \ldots, H$, $a_t \sim \pi(\cdot \mid s_t)$ and
$s_{t+1} \sim P(\cdot \mid s_t, a_t)$: from each initial state its law is the finite trajectory law
of $\pi$ read as a history-dependent policy that, after any history ending in a state $s$, draws its
action from $\pi(\cdot \mid s)$, and these laws are averaged against $\mu$. The $H$-step value of
$\pi$ is

$$
v^{\pi, H} = \sum_{t=1}^{H} \gamma^{t-1} \, \mathbb{E}_{(\mu, \pi)}\big[R(s_t, a_t)\big],
$$

where the expectation is under this law. Rewards enter through their means: the reward at step $t$
is represented by its conditional mean $R(s_t, a_t)$ given $(s_t, a_t)$.

Source: N. Jiang and L. Li, *Doubly Robust Off-policy Value Evaluation for Reinforcement
Learning*, ICML 2016, arXiv:1511.03722v3, §3.1, Eq. (1), which takes $\gamma \in [0, 1]$ and
writes the value as $\mathbb{E}_{\tau \sim (\mu, \pi)}\big[\sum_{t=1}^{H} \gamma^{t-1} r_t\big]$ for
rewards $r_t$ with conditional mean $R(s_t, a_t)$ given $(s_t, a_t)$. -/
noncomputable def hStepValue (M : MDP S A ℝ) (hM : M.Stochastic) (γ : ℝ) (μ : PMF S)
    (π : StochasticPolicy S A) (H : ℕ) : ℝ :=
  ∑ s, (μ s).toReal * ∑ t ∈ Finset.range H,
    γ ^ t * HistoryPolicy.expectedReward M hM π.toHistoryPolicy s t

end Value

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

-- The target value and the four importance-sampling estimates of one dataset.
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
trajectories, each of the form $(s_1, a_1, r_1, \ldots, s_H, a_H, r_H, s_{H+1})$, in the setting
drawn independently from $(\mu, \pi_0)$. The target is the $H$-step value
$v^{\pi_1, H} = \sum_{t=1}^{H} \gamma^{t-1} \, \mathbb{E}_{(\mu, \pi_1)}[R(s_t, a_t)]$ of $\pi_1$
(see `hStepValue`). On a trajectory, the per-step importance ratio is
$\rho_t = \pi_1(a_t \mid s_t) / \pi_0(a_t \mid s_t)$ and the cumulative ratio is
$\rho_{1:t} = \prod_{t'=1}^{t} \rho_{t'}$; on $\tau^{(i)}$ they are $\rho^{(i)}_t$ and
$\rho^{(i)}_{1:t}$, and $w_t = \frac{1}{n} \sum_{i=1}^{n} \rho^{(i)}_{1:t}$ is their average. The
trajectory-wise, step-wise, weighted trajectory-wise and weighted step-wise importance-sampling
estimates of a trajectory of $D$ are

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
$\pi_0(a_t \mid s_t) = 0$, which never happens when $\pi_0$ is soft ($\pi_0(a \mid s) > 0$ for all
$s$ and $a$), and a weighted term is $0$ where the average $w_t$ it divides by is $0$.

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

end OffPolicyEvaluation

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
