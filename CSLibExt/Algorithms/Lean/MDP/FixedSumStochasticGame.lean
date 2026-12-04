/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicy
public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Data.PNat.Find
public import Mathlib.Order.LiminfLimsup

import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary

/-!
# Fixed-sum stochastic games

A fixed-sum two-player stochastic game (`FixedSumStochasticGame S A B`) has a finite set `S` of
states. In each state the agent chooses an action in `A` and the adversary one in `B`; the joint
action pays both players, with a sum that depends only on the state, and moves the play to a
random next state. Both players' payoffs lie in `[0, rmax]`, and the agent's payoffs and the
transitions form the MDP `toMDP` on joint actions. A history of length `t`
(`FixedSumStochasticGame.History`) records `t` steps, each a state, a joint action and the two
payoffs, followed by the state reached; a policy of either player
(`FixedSumStochasticGame.Policy`) maps histories to probability distributions over that player's
actions. Horizons `T` are positive integers (`ℕ+`).

## Main definitions

With finitely many states, agent actions and adversary actions, for a start state `s`, an agent
policy `π` and an adversary policy `ρ`:

* `averageValue G s π ρ T`, written `U(s, π, ρ, T)`: the expected average of the agent's payoffs
  over the first `T` steps, under the law (`HistoryPolicy.law` of `toMDP`) of the play from `s` in
  which, after each history, the two players draw their actions independently from their policies;
* `guaranteedValue G s π T`, written `U(s, π, T)`: the infimum of `U(s, π, ρ, T)` over the
  adversary policies `ρ`;
* `longRunValue G s π`, written `U(s, π)`: the lower limit of `U(s, π, T)` as `T → ∞`;
* `value G π`, written `U(π)`: the infimum of `U(s, π)` over the states `s`;
* `mixingPolicies G ε T`, written `Π(ε, T)`: the agent policies `π` with
  `U(s, π, ρ, t) > U(π) - ε` for every state `s`, adversary policy `ρ` and `t ≥ T`; for `ε > 0`,
  `returnMixingTime G hε π` is the least `T` with `π ∈ Π(ε, T)`, the adversarial `ε`-return
  mixing time of `π`;
* `optValue G ε T s`, written `Opt(Π(ε, T))` from `s`: the supremum of `U(s, π, T)` over
  `π ∈ Π(ε, T)`.

## Main results

* `exists_deterministic_minimizer`: with finitely many states and actions and at least one
  adversary action, for every start state, agent policy and horizon, some deterministic adversary
  policy minimizes `U(s, π, ρ, T)` over all adversary policies `ρ`, so the infimum `U(s, π, T)`
  is a minimum. The proof is backward induction on the adversary's actions over the remaining
  steps.
* `exists_mem_mixingPolicies`: with finitely many states and actions, for every `ε > 0`, every
  agent policy lies in some `Π(ε, T)`, so its adversarial `ε`-return mixing time exists: for each
  state `s`, `U(s, π, T)` exceeds `U(π) - ε` for all large `T`, as its lower limit `U(s, π)` is at
  least `U(π)`, and `U(s, π, ρ, t) ≥ U(s, π, t)`.
* `guaranteedValue_eq_agentMDP`: with finitely many states and agent actions and exactly one
  adversary action, every adversary policy gives an agent policy `π` its guaranteed value
  `U(s, π, T)`, which is the average, over the first `T` steps, of the expected payoffs of the
  history-dependent policy that `π` induces (`mdpPolicy`) in the MDP of the agent's payoffs and
  transitions under the adversary's action (`agentMDP`).
* `exists_policy_ofMDP`: a stochastic MDP with finitely many states and actions and payoffs in
  `[0, rmax]` is the agent's MDP of the game `ofMDP`, whose adversary has the single action `()`,
  and each of its history-dependent policies with every action available is induced by an agent
  policy, whose guaranteed values are its average expected payoffs.

## Other results

`averageValue_eq_sum_expectedReward` writes `U(s, π, ρ, T)` as the average of the expected
payoffs of the steps (`HistoryPolicy.expectedReward`). The values are nonnegative and at most
`rmax`: `U(s, π, ρ, T)` always (`averageValue_nonneg`, `averageValue_le_rmax`) and, when the
adversary has an action, `U(s, π, T)`, `U(s, π)` and `U(π)` (`guaranteedValue_nonneg`,
`guaranteedValue_le_rmax`, `longRunValue_nonneg`, `longRunValue_le_rmax`, `value_nonneg`, and
`value_le_rmax` when there is a state); `U(s, π, T) ≤ U(s, π, ρ, T)`
(`guaranteedValue_le_averageValue`) and `U(π) ≤ U(s, π)` (`value_le_longRunValue`), with equality
at some state when there is one (`exists_longRunValue_eq_value`); the sets `Π(ε, T)` grow with `T`
(`mixingPolicies_mono`); and, when both players have an action, `stageGame G s` is the stage game
in the state `s` as a strategic-form game (`MathlibExt.GameTheory.StrategicGame`), whose two
payoffs have a constant sum (`stageGame_fixedSum`).

## Implementation notes

The source gives both players the action set `{a₁, …, a_k}`. Here the agent's actions `A` and the
adversary's actions `B` may differ, `B = A` being the source's case: an MDP is a game whose
adversary has a single action, while its agent may have several. Infima and suprema are `⨅` and
`⨆` in `ℝ`, which are `0` for an empty family, and the lower limit is `Filter.liminf`. States
and actions lie in `Type`, as histories record real payoffs and `MarkovDecision.History` takes
its two types in one universe; the law of the play is that of the sequences of states and joint
actions, the payoffs being functions of them.

## References

* R. I. Brafman and M. Tennenholtz, *R-max – A General Polynomial Time Algorithm for Near-Optimal
  Reinforcement Learning*, Journal of Machine Learning Research 3 (2002), 213–231: Definition 1
  (Section 2.1, p. 216), the histories, policies and values (p. 217), and the adversarial
  `ε`-return mixing time, `Π(ε, T)` and `Opt(Π(ε, T))` (Section 2.2, p. 217).
-/

@[expose] public section

set_option autoImplicit false

open Filter

namespace Cslib.Algorithms.Lean.MarkovDecision

/-- **Fixed-sum two-player stochastic game.** A fixed-sum two-player stochastic game on a finite
set $S$ of states, in which the agent chooses its actions in a set $A$ and the adversary in a set
$B$, consists of

* for every state $s$ and joint action $(a, b) \in A \times B$, the agent's payoff
  $r(s, (a, b))$ (`reward`) and the adversary's payoff $r'(s, (a, b))$ (`adversaryReward`): the
  reward matrix of the stage game in the state $s$, in strategic form;
* for all states $s, s'$ and every joint action $(a, b)$, the probability $P(s, (a, b), s')$
  (`prob`) of moving from $s$ to $s'$ when the agent plays $a$ and the adversary plays $b$, with
  $P(s, (a, b), s') \ge 0$ and $\sum_{s'} P(s, (a, b), s') = 1$ (`stochastic`);
* a bound $R_{\max}$ (`rmax`),

such that each stage game is fixed-sum, that is, for every state $s$ there is a constant $c_s$
with $r(s, (a, b)) + r'(s, (a, b)) = c_s$ for every joint action $(a, b)$ (`fixedSum`), and both
players' payoffs lie in $[0, R_{\max}]$ (`reward_mem`, `adversaryReward_mem`). The agent's
payoffs and the transition probabilities form the Markov decision process `toMDP` on the joint
actions.

Source: Brafman and Tennenholtz (2002), Definition 1 (Section 2.1, p. 216), with states
$\{1, \dots, N\}$, one action set $\{a_1, \dots, a_k\}$ for both players (here $B = A$) and
$P_M(s, s', a, b)$ for $P(s, (a, b), s')$, and the payoffs normalized to $[0, R_{\max}]$
(p. 217). -/
structure FixedSumStochasticGame (S A B : Type) [Fintype S] extends MDP S (A × B) ℝ where
  /-- The adversary's payoff `adversaryReward s (a, b)` in the state `s` when the agent plays `a`
  and the adversary plays `b`. -/
  adversaryReward : S → A × B → ℝ
  /-- The transition probabilities are nonnegative, and those from a state under a joint action
  sum to `1`. -/
  stochastic : toMDP.Stochastic
  /-- Each stage game is fixed-sum: in each state, the two payoffs have the same sum for every
  joint action. -/
  fixedSum : ∀ s, ∃ c : ℝ, ∀ ab, reward s ab + adversaryReward s ab = c
  /-- The bound `R_max` on the payoffs. -/
  rmax : ℝ
  /-- The agent's payoffs lie in `[0, rmax]`. -/
  reward_mem : ∀ s ab, reward s ab ∈ Set.Icc 0 rmax
  /-- The adversary's payoffs lie in `[0, rmax]`. -/
  adversaryReward_mem : ∀ s ab, adversaryReward s ab ∈ Set.Icc 0 rmax

namespace FixedSumStochasticGame

/-- **History of a fixed-sum stochastic game.** In a two-player stochastic game with states in
$S$, agent actions in $A$ and adversary actions in $B$, a history of length $t \in \mathbb{N}$
consists of $t$ steps, each a triple of a state $s_i$, a joint action $(a_i, b_i)$ and the payoffs
$(x_i, y_i) \in \mathbb{R} \times \mathbb{R}$ of the agent and of the adversary, followed by the
state $s_t$ reached. As in `MarkovDecision.History`, it is stored as $s_0$ followed by the $t$
pairs $(((a_i, b_i), (x_i, y_i)), s_{i+1})$; a history of length $0$ is a state.

Source: Brafman and Tennenholtz (2002), p. 217, where the histories of length $t$ form
$(S \times A^2 \times R)^t \times S$. -/
abbrev History (S A B : Type) (t : ℕ) : Type :=
  MarkovDecision.History S ((A × B) × (ℝ × ℝ)) t

/-- **Policy in a fixed-sum stochastic game.** In a two-player stochastic game with states in
$S$, agent actions in $A$ and adversary actions in $B$, a policy of a player whose actions lie in
$X$ maps every history, of every length $t$, to a probability distribution on $X$ (a `PMF`). The
agent's policies are those with $X = A$, and the adversary's those with $X = B$.

Source: Brafman and Tennenholtz (2002), p. 217. -/
abbrev Policy (S A B X : Type) : Type :=
  (t : ℕ) → History S A B t → PMF X

variable {S A B : Type} [Fintype S] (G : FixedSumStochasticGame S A B)

-- The action sets of the two players of a stage game: the agent is `false`, with the actions
-- `A`, and the adversary is `true`, with the actions `B`.
abbrev stageActions (A B : Type) : Bool → Type := fun p => cond p B A

-- The stage game in the state `s`, as a strategic-form game: the agent (`false`) receives
-- `G.reward s (a, b)` and the adversary (`true`) receives `G.adversaryReward s (a, b)`.
def stageGame [Nonempty A] [Nonempty B] (s : S) :
    MathlibExt.GameTheory.StrategicGame Bool (stageActions A B) where
  payoff p σ := cond p (G.adversaryReward s (σ false, σ true)) (G.reward s (σ false, σ true))
  strategy_nonempty p := match p with
    | false => ‹Nonempty A›
    | true => ‹Nonempty B›

theorem stageGame_fixedSum [Nonempty A] [Nonempty B] (s : S) :
    ∃ c : ℝ, ∀ σ, (G.stageGame s).payoff false σ + (G.stageGame s).payoff true σ = c :=
  let ⟨c, hc⟩ := G.fixedSum s
  ⟨c, fun σ => hc (σ false, σ true)⟩

-- The history, with payoffs, of a sequence of states and joint actions: each step records the
-- two payoffs of its joint action in the state where it is played.
def withPayoffs : (t : ℕ) → MarkovDecision.History S (A × B) t → History S A B t
  | 0, s => s
  | t + 1, h => (withPayoffs t h.1, ((h.2.1, (G.reward (History.last t h.1) h.2.1,
      G.adversaryReward (History.last t h.1) h.2.1)), h.2.2))

-- The states and joint actions of a history, without its payoffs.
private def forgetPayoffs : (t : ℕ) → History S A B t → MarkovDecision.History S (A × B) t
  | 0, s => s
  | t + 1, h => (forgetPayoffs t h.1, (h.2.1.1, h.2.2))

private theorem forgetPayoffs_withPayoffs :
    ∀ (t : ℕ) (h : MarkovDecision.History S (A × B) t), forgetPayoffs t (G.withPayoffs t h) = h
  | 0, _ => rfl
  | t + 1, h => by
    change (forgetPayoffs t (G.withPayoffs t h.1), (h.2.1, h.2.2)) = h
    rw [forgetPayoffs_withPayoffs t h.1]

-- The history-dependent policy of the process of states and joint actions: after a history, the
-- agent and the adversary draw their actions independently, from what their policies give at the
-- history with its payoffs recorded.
noncomputable def jointPolicy (π : Policy S A B A) (ρ : Policy S A B B) :
    HistoryPolicy (fun _ : S => (Set.univ : Set (A × B))) where
  actionLaw t h := (π t (G.withPayoffs t h)).bind fun a => (ρ t (G.withPayoffs t h)).map (a, ·)
  available_mass _ _ _ hab := (hab (Set.mem_univ _)).elim

theorem jointPolicy_actionLaw_apply (π : Policy S A B A) (ρ : Policy S A B B) (t : ℕ)
    (h : MarkovDecision.History S (A × B) t) (a : A) (b : B) :
    (G.jointPolicy π ρ).actionLaw t h (a, b) =
      π t (G.withPayoffs t h) a * ρ t (G.withPayoffs t h) b := by
  change ((π t (G.withPayoffs t h)).bind fun a => (ρ t (G.withPayoffs t h)).map (a, ·)) (a, b) = _
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro b' hb'
      simp [Ne.symm hb']
  · intro a' ha'
    rw [PMF.map_apply]
    simp [Ne.symm ha']

-- The agent's total payoff over the steps of a sequence of states and joint actions.
def totalReward : (t : ℕ) → MarkovDecision.History S (A × B) t → ℝ
  | 0, _ => 0
  | t + 1, h => totalReward t h.1 + G.reward (History.last t h.1) h.2.1

variable [Fintype A] [Fintype B] [DecidableEq S]

/-- **T-step value of a policy pair in a fixed-sum stochastic game.** Let $G$ be a fixed-sum
stochastic game with finitely many states, agent actions and adversary actions, agent payoffs $r$
and transition probabilities $P$. For a start state $s$, an agent policy $\pi$, an adversary
policy $\rho$ and a horizon $T \ge 1$, the value $U(s, \pi, \rho, T)$ is the expected average of
the agent's payoffs over the first $T$ steps:

$$U(s, \pi, \rho, T) = \sum_{h} \mathbb{P}(h) \, \frac{1}{T} \sum_{i < T} r(s_i, (a_i, b_i)),$$

the sum running over the sequences
$h = (s_0, (a_0, b_0), s_1, \dots, (a_{T-1}, b_{T-1}), s_T)$ of states and joint actions, where
$\mathbb{P}$ is the law (`HistoryPolicy.law` of `toMDP`) of the play from $s_0 = s$ in which, at
each step $i$, the agent and the adversary draw $a_i$ and $b_i$ independently, from $\pi$ and
$\rho$ at the history of the first $i$ steps with their payoffs recorded, and the next state
$s_{i+1}$ is drawn from $P(s_i, (a_i, b_i), \cdot)$.

Source: Brafman and Tennenholtz (2002), p. 217. -/
noncomputable def averageValue (s : S) (π : Policy S A B A) (ρ : Policy S A B B) (T : ℕ+) : ℝ :=
  ∑ h : MarkovDecision.History S (A × B) T,
    (HistoryPolicy.law G.toMDP G.stochastic (G.jointPolicy π ρ) s T h).toReal *
      (G.totalReward T h / (T : ℕ))

/-- **Guaranteed T-step value in a fixed-sum stochastic game.** Let $G$ be a fixed-sum
stochastic game with finitely many states, agent actions and adversary actions. For a start state
$s$, an agent policy $\pi$ and a horizon $T \ge 1$, the value that $\pi$ guarantees in $T$ steps
from $s$ is $U(s, \pi, T) = \inf_\rho U(s, \pi, \rho, T)$, the infimum of the $T$-step values
`averageValue` over all adversary policies $\rho$ (`⨅` in `ℝ`, which is $0$ for an empty
family).

Source: Brafman and Tennenholtz (2002), p. 217, which writes this infimum as a minimum. -/
noncomputable def guaranteedValue (s : S) (π : Policy S A B A) (T : ℕ+) : ℝ :=
  ⨅ ρ : Policy S A B B, G.averageValue s π ρ T

/-- **Long-run guaranteed value in a fixed-sum stochastic game.** Let $G$ be a fixed-sum
stochastic game with finitely many states, agent actions and adversary actions. For a start state
$s$ and an agent policy $\pi$, the long-run value of $\pi$ from $s$ is the lower limit
$U(s, \pi) = \liminf_{T \to \infty} U(s, \pi, T)$ of the guaranteed $T$-step values
`guaranteedValue` over the horizons $T \ge 1$ (`Filter.liminf` along `atTop`).

Source: Brafman and Tennenholtz (2002), p. 217. -/
noncomputable def longRunValue (s : S) (π : Policy S A B A) : ℝ :=
  liminf (fun T : ℕ+ => G.guaranteedValue s π T) atTop

/-- **Value of an agent policy in a fixed-sum stochastic game.** Let $G$ be a fixed-sum
stochastic game with finitely many states, agent actions and adversary actions. The value of an
agent policy $\pi$ is $U(\pi) = \inf_s U(s, \pi)$, the infimum of the long-run values
`longRunValue` over the states $s$ (`⨅` in `ℝ`, which is $0$ for an empty family).

Source: Brafman and Tennenholtz (2002), p. 217, which writes this infimum over the finitely many
states as a minimum. -/
noncomputable def value (π : Policy S A B A) : ℝ :=
  ⨅ s : S, G.longRunValue s π

/-- **Fixed-sum stochastic game policies with adversarial ε-return mixing time at most T.** Let
$G$ be a fixed-sum stochastic game with finitely many states, agent actions and adversary actions.
For $\varepsilon \in \mathbb{R}$ and $T \ge 1$, the set $\Pi(\varepsilon, T)$ consists of the agent
policies $\pi$ such that for every start state $s$, every adversary policy $\rho$ and every
$t \ge T$, $U(s, \pi, \rho, t) > U(\pi) - \varepsilon$, where $U(s, \pi, \rho, t)$ is the
$t$-step value `averageValue` and $U(\pi)$ the value `value`.

Source: Brafman and Tennenholtz (2002), Section 2.2, p. 217, for $\varepsilon > 0$. -/
def mixingPolicies (ε : ℝ) (T : ℕ+) : Set (Policy S A B A) :=
  {π | ∀ (s : S) (ρ : Policy S A B B) (t : ℕ+), T ≤ t → G.value π - ε < G.averageValue s π ρ t}

/-! ### Values -/

theorem sum_law_toReal (π : Policy S A B A) (ρ : Policy S A B B) (s : S) (t : ℕ) :
    ∑ h : MarkovDecision.History S (A × B) t,
      (HistoryPolicy.law G.toMDP G.stochastic (G.jointPolicy π ρ) s t h).toReal = 1 :=
  (isRowStochastic_ofPMF fun _ : Unit =>
    HistoryPolicy.law G.toMDP G.stochastic (G.jointPolicy π ρ) s t).2 ()

omit [Fintype A] [Fintype B] [DecidableEq S] in
theorem totalReward_nonneg : ∀ (t : ℕ) (h : MarkovDecision.History S (A × B) t),
    0 ≤ G.totalReward t h
  | 0, _ => le_rfl
  | t + 1, h => add_nonneg (totalReward_nonneg t h.1) (G.reward_mem _ _).1

omit [Fintype A] [Fintype B] [DecidableEq S] in
theorem totalReward_le : ∀ (t : ℕ) (h : MarkovDecision.History S (A × B) t),
    G.totalReward t h ≤ t * G.rmax
  | 0, _ => by simp [totalReward]
  | t + 1, h => by
    have h1 := totalReward_le t h.1
    have h2 := (G.reward_mem (History.last t h.1) h.2.1).2
    simp only [totalReward]
    push_cast
    linarith

theorem averageValue_nonneg (s : S) (π : Policy S A B A) (ρ : Policy S A B B) (T : ℕ+) :
    0 ≤ G.averageValue s π ρ T :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
    (div_nonneg (G.totalReward_nonneg _ _) (Nat.cast_nonneg _))

theorem averageValue_le_rmax (s : S) (π : Policy S A B A) (ρ : Policy S A B B) (T : ℕ+) :
    G.averageValue s π ρ T ≤ G.rmax := by
  have hT : (0 : ℝ) < ((T : ℕ) : ℝ) := by exact_mod_cast T.pos
  calc G.averageValue s π ρ T
      ≤ ∑ h : MarkovDecision.History S (A × B) T,
          (HistoryPolicy.law G.toMDP G.stochastic (G.jointPolicy π ρ) s T h).toReal * G.rmax := by
        refine Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [div_le_iff₀ hT]
        linarith [G.totalReward_le T h]
    _ = G.rmax := by rw [← Finset.sum_mul, G.sum_law_toReal, one_mul]

theorem averageValue_eq_div (s : S) (π : Policy S A B A) (ρ : Policy S A B B) (T : ℕ+) :
    G.averageValue s π ρ T =
      (∑ h : MarkovDecision.History S (A × B) T,
        (HistoryPolicy.law G.toMDP G.stochastic (G.jointPolicy π ρ) s T h).toReal *
          G.totalReward T h) / (T : ℕ) := by
  rw [averageValue, Finset.sum_div]
  exact Finset.sum_congr rfl fun h _ => (mul_div_assoc _ _ _).symm

theorem sum_law_mul_totalReward (π : Policy S A B A) (ρ : Policy S A B B) (s₀ : S) :
    ∀ T : ℕ, ∑ h : MarkovDecision.History S (A × B) T,
        (HistoryPolicy.law G.toMDP G.stochastic (G.jointPolicy π ρ) s₀ T h).toReal *
          G.totalReward T h =
      ∑ t ∈ Finset.range T,
        HistoryPolicy.expectedReward G.toMDP G.stochastic (G.jointPolicy π ρ) s₀ t
  | 0 => by simp [totalReward]
  | T + 1 => by
    rw [Finset.sum_range_succ, ← sum_law_mul_totalReward π ρ s₀ T]
    unfold HistoryPolicy.expectedReward
    change ∑ p : MarkovDecision.History S (A × B) T × ((A × B) × S),
        (HistoryPolicy.law G.toMDP G.stochastic (G.jointPolicy π ρ) s₀ (T + 1) p).toReal *
          (G.totalReward T p.1 + G.reward (History.last T p.1) p.2.1) = _
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    rw [← Finset.sum_mul, HistoryPolicy.sum_law_succ_toReal]

theorem averageValue_eq_sum_expectedReward (s : S) (π : Policy S A B A) (ρ : Policy S A B B)
    (T : ℕ+) :
    G.averageValue s π ρ T =
      (∑ t ∈ Finset.range T,
        HistoryPolicy.expectedReward G.toMDP G.stochastic (G.jointPolicy π ρ) s t) / (T : ℕ) := by
  rw [averageValue_eq_div, sum_law_mul_totalReward]

theorem guaranteedValue_nonneg (s : S) (π : Policy S A B A) (T : ℕ+) :
    0 ≤ G.guaranteedValue s π T :=
  Real.iInf_nonneg fun ρ => G.averageValue_nonneg s π ρ T

theorem guaranteedValue_le_averageValue (s : S) (π : Policy S A B A) (T : ℕ+)
    (ρ : Policy S A B B) : G.guaranteedValue s π T ≤ G.averageValue s π ρ T :=
  ciInf_le ⟨0, by rintro _ ⟨ρ', rfl⟩; exact G.averageValue_nonneg s π ρ' T⟩ ρ

theorem guaranteedValue_le_rmax [Nonempty B] (s : S) (π : Policy S A B A) (T : ℕ+) :
    G.guaranteedValue s π T ≤ G.rmax :=
  (G.guaranteedValue_le_averageValue s π T fun _ _ => PMF.pure (Classical.arbitrary B)).trans
    (G.averageValue_le_rmax _ _ _ _)

theorem longRunValue_nonneg [Nonempty B] (s : S) (π : Policy S A B A) :
    0 ≤ G.longRunValue s π :=
  le_liminf_of_le (isCoboundedUnder_ge_of_le atTop fun T => G.guaranteedValue_le_rmax s π T)
    (Eventually.of_forall fun T => G.guaranteedValue_nonneg s π T)

theorem longRunValue_le_rmax [Nonempty B] (s : S) (π : Policy S A B A) :
    G.longRunValue s π ≤ G.rmax :=
  liminf_le_of_le (isBoundedUnder_of ⟨0, fun T => G.guaranteedValue_nonneg s π T⟩)
    fun _ hb => let ⟨T, hT⟩ := hb.exists; hT.trans (G.guaranteedValue_le_rmax s π T)

theorem value_le_longRunValue (π : Policy S A B A) (s : S) : G.value π ≤ G.longRunValue s π :=
  ciInf_le (Set.finite_range _).bddBelow s

theorem value_nonneg [Nonempty B] (π : Policy S A B A) : 0 ≤ G.value π :=
  Real.iInf_nonneg fun s => G.longRunValue_nonneg s π

theorem value_le_rmax [Nonempty B] [Nonempty S] (π : Policy S A B A) : G.value π ≤ G.rmax :=
  (G.value_le_longRunValue π (Classical.arbitrary S)).trans (G.longRunValue_le_rmax _ π)

theorem exists_longRunValue_eq_value [Nonempty S] (π : Policy S A B A) :
    ∃ s, G.longRunValue s π = G.value π :=
  exists_eq_ciInf_of_finite

/-! ### The minimum over adversary policies -/

-- The agent's expected payoff in the next step plus the expectation of `W` at the next history,
-- after the history `h` of `t` steps, when the agent follows `π` and the adversary plays `b`.
private noncomputable def stepValue (π : Policy S A B A) (t : ℕ)
    (W : MarkovDecision.History S (A × B) (t + 1) → ℝ) (h : MarkovDecision.History S (A × B) t)
    (b : B) : ℝ :=
  ∑ a, (π t (G.withPayoffs t h) a).toReal *
    (G.reward (History.last t h) (a, b) +
      ∑ s', G.prob (History.last t h) (a, b) s' * W (h, (a, b), s'))

omit [Fintype A] [Fintype B] [DecidableEq S] in
private theorem sum_toReal_pmf {X : Type} [Fintype X] (q : PMF X) : ∑ x, (q x).toReal = 1 :=
  (isRowStochastic_ofPMF fun _ : Unit => q).2 ()

omit [DecidableEq S] in
private theorem sum_actionLaw_step (π : Policy S A B A) (ρ : Policy S A B B) (t : ℕ)
    (x : MarkovDecision.History S (A × B) t)
    (W : MarkovDecision.History S (A × B) (t + 1) → ℝ) :
    ∑ ab, ((G.jointPolicy π ρ).actionLaw t x ab).toReal *
        ∑ s', G.prob (History.last t x) ab s' *
          (G.totalReward (t + 1) (x, ab, s') + W (x, ab, s')) =
      G.totalReward t x + ∑ b, (ρ t (G.withPayoffs t x) b).toReal * G.stepValue π t W x b := by
  have hrow : ∀ ab, ∑ s', G.prob (History.last t x) ab s' *
      (G.totalReward (t + 1) (x, ab, s') + W (x, ab, s')) =
      G.totalReward t x + (G.reward (History.last t x) ab +
        ∑ s', G.prob (History.last t x) ab s' * W (x, ab, s')) := by
    intro ab
    simp only [totalReward, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      G.stochastic.2, one_mul]
    ring
  calc ∑ ab, ((G.jointPolicy π ρ).actionLaw t x ab).toReal *
        ∑ s', G.prob (History.last t x) ab s' *
          (G.totalReward (t + 1) (x, ab, s') + W (x, ab, s'))
      = ∑ ab, ((G.jointPolicy π ρ).actionLaw t x ab).toReal *
          (G.totalReward t x + (G.reward (History.last t x) ab +
            ∑ s', G.prob (History.last t x) ab s' * W (x, ab, s'))) :=
        Finset.sum_congr rfl fun ab _ => by rw [hrow ab]
    _ = (∑ ab, ((G.jointPolicy π ρ).actionLaw t x ab).toReal) * G.totalReward t x +
          ∑ ab, ((G.jointPolicy π ρ).actionLaw t x ab).toReal *
            (G.reward (History.last t x) ab +
              ∑ s', G.prob (History.last t x) ab s' * W (x, ab, s')) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ab _ => by ring
    _ = _ := by
        rw [sum_toReal_pmf, one_mul, Fintype.sum_prod_type, Finset.sum_comm]
        refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
        rw [stepValue, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [jointPolicy_actionLaw_apply, ENNReal.toReal_mul]
        ring

private theorem sum_law_succ_step (π : Policy S A B A) (ρ : Policy S A B B) (s₀ : S) (k : ℕ)
    (W : MarkovDecision.History S (A × B) (k + 1) → ℝ) :
    ∑ h : MarkovDecision.History S (A × B) (k + 1),
        (HistoryPolicy.law G.toMDP G.stochastic (G.jointPolicy π ρ) s₀ (k + 1) h).toReal *
          (G.totalReward (k + 1) h + W h) =
      ∑ x : MarkovDecision.History S (A × B) k,
        (HistoryPolicy.law G.toMDP G.stochastic (G.jointPolicy π ρ) s₀ k x).toReal *
          (G.totalReward k x + ∑ b, (ρ k (G.withPayoffs k x) b).toReal *
            G.stepValue π k W x b) := by
  refine (HistoryPolicy.sum_law_succ_mul G.toMDP G.stochastic (G.jointPolicy π ρ) s₀ k
    (fun x ab s' => G.totalReward (k + 1) (x, ab, s') + W (x, ab, s'))).trans ?_
  exact Finset.sum_congr rfl fun x _ => by rw [G.sum_actionLaw_step]

private theorem law_zero_toReal (π : Policy S A B A) (ρ : Policy S A B B) (s₀ : S)
    (x : MarkovDecision.History S (A × B) 0) :
    (HistoryPolicy.law G.toMDP G.stochastic (G.jointPolicy π ρ) s₀ 0 x).toReal =
      if x = s₀ then 1 else 0 := by
  rw [HistoryPolicy.law_toReal_apply, HistoryPolicy.weight, HistoryPolicy.factors,
    History.origin, List.prod_nil, mul_one]

variable [Nonempty B]

-- The least expected total payoff of the agent over `n` more steps after the history `h` of `t`
-- steps, when the agent follows `π`: backward induction over the adversary's actions.
private noncomputable def minRemaining (π : Policy S A B A) :
    (n t : ℕ) → MarkovDecision.History S (A × B) t → ℝ
  | 0, _, _ => 0
  | n + 1, t, h => Finset.univ.inf' Finset.univ_nonempty
      (G.stepValue π t (minRemaining π n (t + 1)) h)

-- An adversary action attaining the minimum in `minRemaining` when `T - t` steps are left.
private noncomputable def bestAction (π : Policy S A B A) (T t : ℕ)
    (h : MarkovDecision.History S (A × B) t) : B :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (G.stepValue π t (G.minRemaining π (T - (t + 1)) (t + 1)) h)).choose

omit [DecidableEq S] in
private theorem stepValue_bestAction (π : Policy S A B A) (T t : ℕ)
    (h : MarkovDecision.History S (A × B) t) :
    G.stepValue π t (G.minRemaining π (T - (t + 1)) (t + 1)) h (G.bestAction π T t h) =
      Finset.univ.inf' Finset.univ_nonempty
        (G.stepValue π t (G.minRemaining π (T - (t + 1)) (t + 1)) h) :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty _).choose_spec.2.symm

-- The deterministic adversary policy that plays `bestAction` for the horizon `T`.
private noncomputable def bestResponse (π : Policy S A B A) (T : ℕ) : Policy S A B B :=
  fun t h => PMF.pure (G.bestAction π T t (forgetPayoffs t h))

omit [DecidableEq S] in
private theorem minRemaining_le_sum_step (π : Policy S A B A) (ρ : Policy S A B B) (T k : ℕ)
    (hk : k < T) (x : MarkovDecision.History S (A × B) k) :
    G.minRemaining π (T - k) k x ≤ ∑ b, (ρ k (G.withPayoffs k x) b).toReal *
      G.stepValue π k (G.minRemaining π (T - (k + 1)) (k + 1)) x b := by
  obtain ⟨n, hn⟩ : ∃ n, T - k = n + 1 := ⟨T - (k + 1), by omega⟩
  have hn' : T - (k + 1) = n := by omega
  rw [hn, hn', minRemaining]
  calc Finset.univ.inf' Finset.univ_nonempty (G.stepValue π k (G.minRemaining π n (k + 1)) x)
      = ∑ b, (ρ k (G.withPayoffs k x) b).toReal *
          Finset.univ.inf' Finset.univ_nonempty
            (G.stepValue π k (G.minRemaining π n (k + 1)) x) := by
        rw [← Finset.sum_mul, sum_toReal_pmf, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
        (Finset.inf'_le _ (Finset.mem_univ b)) ENNReal.toReal_nonneg

omit [DecidableEq S] in
private theorem minRemaining_eq_sum_bestResponse (π : Policy S A B A) (T k : ℕ) (hk : k < T)
    (x : MarkovDecision.History S (A × B) k) :
    G.minRemaining π (T - k) k x = ∑ b, (G.bestResponse π T k (G.withPayoffs k x) b).toReal *
      G.stepValue π k (G.minRemaining π (T - (k + 1)) (k + 1)) x b := by
  have hT : T - k = T - (k + 1) + 1 := by omega
  rw [hT, minRemaining, bestResponse, forgetPayoffs_withPayoffs,
    Finset.sum_eq_single (G.bestAction π T k x), PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
    stepValue_bestAction]
  · intro b _ hb
    rw [PMF.pure_apply_of_ne _ _ hb, ENNReal.toReal_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

private theorem minRemaining_le_sum_law (π : Policy S A B A) (ρ : Policy S A B B) (s₀ : S)
    (T : ℕ) :
    ∀ k ≤ T, G.minRemaining π T 0 s₀ ≤
      ∑ x : MarkovDecision.History S (A × B) k,
        (HistoryPolicy.law G.toMDP G.stochastic (G.jointPolicy π ρ) s₀ k x).toReal *
          (G.totalReward k x + G.minRemaining π (T - k) k x)
  | 0, _ => by
    rw [Finset.sum_eq_single (s₀ : MarkovDecision.History S (A × B) 0)]
    · rw [G.law_zero_toReal, ite_eq_left rfl, one_mul, totalReward, zero_add, Nat.sub_zero]
    · intro x _ hx
      rw [G.law_zero_toReal, ite_eq_right hx, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  | k + 1, hk => by
    refine (minRemaining_le_sum_law π ρ s₀ T k (by omega)).trans ?_
    rw [G.sum_law_succ_step]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (G.minRemaining_le_sum_step π ρ T k (by omega) x)) ENNReal.toReal_nonneg

private theorem minRemaining_eq_sum_law_bestResponse (π : Policy S A B A) (s₀ : S) (T : ℕ) :
    ∀ k ≤ T, G.minRemaining π T 0 s₀ =
      ∑ x : MarkovDecision.History S (A × B) k,
        (HistoryPolicy.law G.toMDP G.stochastic (G.jointPolicy π (G.bestResponse π T)) s₀ k
          x).toReal * (G.totalReward k x + G.minRemaining π (T - k) k x)
  | 0, _ => by
    rw [Finset.sum_eq_single (s₀ : MarkovDecision.History S (A × B) 0)]
    · rw [G.law_zero_toReal, ite_eq_left rfl, one_mul, totalReward, zero_add, Nat.sub_zero]
    · intro x _ hx
      rw [G.law_zero_toReal, ite_eq_right hx, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  | k + 1, hk => by
    rw [minRemaining_eq_sum_law_bestResponse π s₀ T k (by omega), G.sum_law_succ_step]
    exact Finset.sum_congr rfl fun x _ => by
      rw [G.minRemaining_eq_sum_bestResponse π T k (by omega) x]

private theorem averageValue_bestResponse_le (s : S) (π : Policy S A B A) (T : ℕ+)
    (ρ : Policy S A B B) :
    G.averageValue s π (G.bestResponse π T) T ≤ G.averageValue s π ρ T := by
  rw [averageValue_eq_div, averageValue_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h1 := G.minRemaining_eq_sum_law_bestResponse π s T T le_rfl
  have h2 := G.minRemaining_le_sum_law π ρ s T T le_rfl
  simp only [Nat.sub_self, minRemaining, add_zero] at h1 h2
  linarith

/-- **A deterministic adversary attains the guaranteed value in a fixed-sum stochastic game.** Let
$G$ be a fixed-sum stochastic game with finitely many states and finitely many agent and adversary
actions, of which the adversary has at least one. For every start state $s$, agent policy $\pi$
and horizon $T \ge 1$, some deterministic adversary policy $\rho$, one whose distribution after
every history is a point mass, minimizes the $T$-step value: $U(s, \pi, \rho, T) \le
U(s, \pi, \rho', T)$ for every adversary policy $\rho'$. So the guaranteed value $U(s, \pi, T)$,
the infimum of these values, is the minimum $U(s, \pi, \rho, T)$.

Source: Brafman and Tennenholtz (2002), p. 217, writes the guaranteed value as a minimum over the
adversary's policies; no source read here states that the minimum is attained. The proof is
backward induction on the adversary's actions over the remaining steps. -/
theorem exists_deterministic_minimizer (s : S) (π : Policy S A B A) (T : ℕ+) :
    ∃ ρ : Policy S A B B, (∀ t h, ∃ b, ρ t h = PMF.pure b) ∧
      G.guaranteedValue s π T = G.averageValue s π ρ T ∧
      ∀ ρ' : Policy S A B B, G.averageValue s π ρ T ≤ G.averageValue s π ρ' T :=
  ⟨G.bestResponse π T, fun _ _ => ⟨_, rfl⟩,
    le_antisymm (G.guaranteedValue_le_averageValue s π T _)
      (le_ciInf (G.averageValue_bestResponse_le s π T)),
    G.averageValue_bestResponse_le s π T⟩

/-! ### Mixing times -/

omit [Nonempty B] in
/-- **Every agent policy in a fixed-sum stochastic game has an adversarial ε-return mixing time.**
Let $G$ be a fixed-sum stochastic game with finitely many states, agent actions and adversary
actions. For every $\varepsilon > 0$ and every agent policy $\pi$ there is $T \ge 1$ with
$\pi \in \Pi(\varepsilon, T)$: for every start state $s$, every adversary policy $\rho$ and every
$t \ge T$, $U(s, \pi, \rho, t) > U(\pi) - \varepsilon$. So the least such $T$, the adversarial
$\varepsilon$-return mixing time `returnMixingTime` of $\pi$, exists.

Source: Brafman and Tennenholtz (2002), Section 2.2, p. 217, defines $\Pi(\varepsilon, T)$ and the
mixing time as the smallest such $T$; no source read here states that one exists. -/
theorem exists_mem_mixingPolicies {ε : ℝ} (hε : 0 < ε) (π : Policy S A B A) :
    ∃ T : ℕ+, π ∈ G.mixingPolicies ε T := by
  have hev : ∀ s : S, ∀ᶠ T : ℕ+ in atTop, G.value π - ε < G.guaranteedValue s π T := fun s =>
    eventually_lt_of_lt_liminf ((sub_lt_self _ hε).trans_le (G.value_le_longRunValue π s))
      (isBoundedUnder_of ⟨0, fun T => G.guaranteedValue_nonneg s π T⟩)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_all.2 hev)
  exact ⟨T, fun s ρ t ht => (hT t ht s).trans_le (G.guaranteedValue_le_averageValue s π t ρ)⟩

/-- **Adversarial ε-return mixing time in a fixed-sum stochastic game.** Let $G$ be a fixed-sum
stochastic game with finitely many states, agent actions and adversary actions. For
$\varepsilon > 0$, the adversarial $\varepsilon$-return mixing time of an agent policy $\pi$ is the
least $T \ge 1$ with $\pi \in \Pi(\varepsilon, T)$, the set `mixingPolicies` (`PNat.find`).

Source: Brafman and Tennenholtz (2002), Section 2.2, p. 217. -/
noncomputable def returnMixingTime {ε : ℝ} (hε : 0 < ε) (π : Policy S A B A) : ℕ+ :=
  @PNat.find (fun T => π ∈ G.mixingPolicies ε T) (Classical.decPred _)
    (G.exists_mem_mixingPolicies hε π)

omit [Nonempty B] in
theorem returnMixingTime_mem {ε : ℝ} (hε : 0 < ε) (π : Policy S A B A) :
    π ∈ G.mixingPolicies ε (G.returnMixingTime hε π) :=
  @PNat.find_spec (fun T => π ∈ G.mixingPolicies ε T) (Classical.decPred _)
    (G.exists_mem_mixingPolicies hε π)

omit [Nonempty B] in
theorem returnMixingTime_le {ε : ℝ} (hε : 0 < ε) {π : Policy S A B A} {T : ℕ+}
    (hT : π ∈ G.mixingPolicies ε T) : G.returnMixingTime hε π ≤ T :=
  @PNat.find_min' (fun T => π ∈ G.mixingPolicies ε T) (Classical.decPred _)
    (G.exists_mem_mixingPolicies hε π) T hT

omit [Nonempty B] in
theorem mixingPolicies_mono {ε : ℝ} {T T' : ℕ+} (h : T ≤ T') :
    G.mixingPolicies ε T ⊆ G.mixingPolicies ε T' :=
  fun _ hπ s ρ t ht => hπ s ρ t (h.trans ht)

/-- **Optimal guaranteed return among mixing policies in a fixed-sum stochastic game.** Let $G$
be a fixed-sum stochastic game with finitely many states, agent actions and adversary actions. For
$\varepsilon \in \mathbb{R}$, $T \ge 1$ and a start state $s$, the optimal return
$\mathrm{Opt}(\Pi(\varepsilon, T))$ from $s$ is the supremum of the guaranteed $T$-step values
$U(s, \pi, T)$ (`guaranteedValue`) over the agent policies $\pi \in \Pi(\varepsilon, T)$, the set
`mixingPolicies` (`⨆` in `ℝ`, which is $0$ when $\Pi(\varepsilon, T)$ is empty).

Source: Brafman and Tennenholtz (2002), Section 2.2, p. 217, which leaves the start state
unspecified. -/
noncomputable def optValue (ε : ℝ) (T : ℕ+) (s : S) : ℝ :=
  ⨆ π : G.mixingPolicies ε T, G.guaranteedValue s π T

theorem guaranteedValue_le_optValue {ε : ℝ} {T : ℕ+} {π : Policy S A B A}
    (hπ : π ∈ G.mixingPolicies ε T) (s : S) : G.guaranteedValue s π T ≤ G.optValue ε T s :=
  le_ciSup (f := fun π : G.mixingPolicies ε T => G.guaranteedValue s π T)
    ⟨G.rmax, by rintro _ ⟨π', rfl⟩; exact G.guaranteedValue_le_rmax s π' T⟩ ⟨π, hπ⟩

omit [Nonempty B] in
theorem optValue_nonneg (ε : ℝ) (T : ℕ+) (s : S) : 0 ≤ G.optValue ε T s :=
  Real.iSup_nonneg fun π => G.guaranteedValue_nonneg s π T

theorem optValue_le_rmax [Nonempty A] (ε : ℝ) (T : ℕ+) (s : S) : G.optValue ε T s ≤ G.rmax :=
  Real.iSup_le (fun π => G.guaranteedValue_le_rmax s π T)
    ((G.reward_mem s (Classical.arbitrary A, Classical.arbitrary B)).1.trans
      (G.reward_mem s (Classical.arbitrary A, Classical.arbitrary B)).2)

end FixedSumStochasticGame

/-! ### Games whose adversary has a single action -/

namespace FixedSumStochasticGame

variable {S A B : Type} [Fintype S] (G : FixedSumStochasticGame S A B)

-- The states and agent actions of a sequence of states and joint actions.
private def dropAdversary :
    (t : ℕ) → MarkovDecision.History S (A × B) t → MarkovDecision.History S A t
  | 0, s => s
  | t + 1, h => (dropAdversary t h.1, (h.2.1.1, h.2.2))

section SingleAdversaryAction

variable [Unique B]

-- A sequence of states and agent actions, with the adversary's only action at each step.
def withDefault : (t : ℕ) → MarkovDecision.History S A t → MarkovDecision.History S (A × B) t
  | 0, s => s
  | t + 1, h => (withDefault t h.1, ((h.2.1, default), h.2.2))

omit [Fintype S] in
private theorem dropAdversary_withDefault :
    ∀ (t : ℕ) (h : MarkovDecision.History S A t), dropAdversary t (withDefault (B := B) t h) = h
  | 0, _ => rfl
  | t + 1, h => by
    change (dropAdversary t (withDefault (B := B) t h.1), (h.2.1, h.2.2)) = h
    rw [dropAdversary_withDefault t h.1]

omit [Fintype S] in
private theorem withDefault_dropAdversary :
    ∀ (t : ℕ) (h : MarkovDecision.History S (A × B) t), withDefault t (dropAdversary t h) = h
  | 0, _ => rfl
  | t + 1, h => by
    change (withDefault t (dropAdversary t h.1), ((h.2.1.1, default), h.2.2)) = h
    rw [withDefault_dropAdversary t h.1, Unique.default_eq h.2.1.2]

omit [Fintype S] in
private theorem last_withDefault :
    ∀ (t : ℕ) (h : MarkovDecision.History S A t),
      History.last t (withDefault (B := B) t h) = History.last t h
  | 0, _ => rfl
  | _ + 1, _ => rfl

-- Sequences of states and agent actions are those of states and joint actions.
private def historyEquiv (t : ℕ) :
    MarkovDecision.History S A t ≃ MarkovDecision.History S (A × B) t where
  toFun := withDefault t
  invFun := dropAdversary t
  left_inv := dropAdversary_withDefault t
  right_inv := withDefault_dropAdversary t

-- The MDP of the agent: its payoffs, and the transitions, under the adversary's only action.
def agentMDP : MDP S A ℝ where
  reward s a := G.reward s (a, default)
  prob s a s' := G.prob s (a, default) s'

theorem agentMDP_stochastic : G.agentMDP.Stochastic :=
  ⟨fun s a s' => G.stochastic.1 s (a, default) s', fun s a => G.stochastic.2 s (a, default)⟩

-- The history-dependent policy of `agentMDP` that an agent policy induces: after a history of
-- states and agent actions, it plays what the agent policy plays at that history with the
-- adversary's only action and the payoffs recorded.
noncomputable def mdpPolicy (π : Policy S A B A) :
    HistoryPolicy (fun _ : S => (Set.univ : Set A)) where
  actionLaw t h := π t (G.withPayoffs t (withDefault t h))
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

omit [Fintype S] in
private theorem pmf_apply_of_unique (q : PMF B) (b : B) : q b = 1 := by
  rw [← q.tsum_coe, tsum_eq_single b fun b' hb' => (hb' (Subsingleton.elim b' b)).elim]

variable [Fintype A] [DecidableEq S]

private theorem law_withDefault_toReal (π : Policy S A B A) (ρ : Policy S A B B) (s₀ : S) :
    ∀ (t : ℕ) (h : MarkovDecision.History S A t),
      (HistoryPolicy.law G.toMDP G.stochastic (G.jointPolicy π ρ) s₀ t (withDefault t h)).toReal =
        (HistoryPolicy.law G.agentMDP G.agentMDP_stochastic (G.mdpPolicy π) s₀ t h).toReal
  | 0, h => by
    rw [HistoryPolicy.law_toReal_apply, HistoryPolicy.law_toReal_apply]
    rfl
  | t + 1, h => by
    change (HistoryPolicy.law G.toMDP G.stochastic (G.jointPolicy π ρ) s₀ (t + 1)
        (withDefault t h.1, (h.2.1, default), h.2.2)).toReal =
      (HistoryPolicy.law G.agentMDP G.agentMDP_stochastic (G.mdpPolicy π) s₀ (t + 1)
        (h.1, h.2.1, h.2.2)).toReal
    rw [HistoryPolicy.law_toReal_apply_succ, HistoryPolicy.law_toReal_apply_succ,
      law_withDefault_toReal π ρ s₀ t h.1, last_withDefault, jointPolicy_actionLaw_apply,
      pmf_apply_of_unique _ default, mul_one]
    rfl

private theorem expectedReward_jointPolicy (π : Policy S A B A) (ρ : Policy S A B B) (s₀ : S)
    (t : ℕ) :
    HistoryPolicy.expectedReward G.toMDP G.stochastic (G.jointPolicy π ρ) s₀ t =
      HistoryPolicy.expectedReward G.agentMDP G.agentMDP_stochastic (G.mdpPolicy π) s₀ t := by
  unfold HistoryPolicy.expectedReward
  symm
  refine Fintype.sum_equiv (historyEquiv (B := B) (t + 1)) _ _ fun q => ?_
  change _ = (HistoryPolicy.law G.toMDP G.stochastic (G.jointPolicy π ρ) s₀ (t + 1)
      (withDefault (t + 1) q)).toReal *
        G.reward (History.last t (withDefault t q.1)) (q.2.1, default)
  rw [law_withDefault_toReal, last_withDefault]
  rfl

theorem averageValue_eq_agentMDP (s : S) (π : Policy S A B A) (ρ : Policy S A B B) (T : ℕ+) :
    G.averageValue s π ρ T =
      (∑ t ∈ Finset.range T,
        HistoryPolicy.expectedReward G.agentMDP G.agentMDP_stochastic (G.mdpPolicy π) s t) /
          (T : ℕ) := by
  rw [averageValue_eq_sum_expectedReward]
  simp only [expectedReward_jointPolicy]

/-- **A fixed-sum stochastic game whose adversary has one action is a Markov decision process.**
Let $G$ be a fixed-sum stochastic game with finitely many states and agent actions whose adversary
has exactly one action $b_0$. Let $M$ be the Markov decision process of the agent's payoffs and
transitions under $b_0$, with payoff $r(s, (a, b_0))$ and transition probabilities
$P(s, (a, b_0), s')$ for the action $a$ in the state $s$ (`agentMDP`, stochastic by
`agentMDP_stochastic`). For an agent policy $\pi$, let $\tilde\pi$ be the history-dependent policy
of $M$ that plays, after a history of states and agent actions, what $\pi$ plays at that history
with the action $b_0$ and the payoffs recorded at every step (`mdpPolicy`). Then for every start
state $s$ and horizon $T \ge 1$, every adversary policy $\rho$ gives $\pi$ its guaranteed value,
$U(s, \pi, \rho, T) = U(s, \pi, T)$, and

$$U(s, \pi, T) = \frac{1}{T} \sum_{t < T} \mathbb{E}_s^{\tilde\pi}\left[r(s_t, (a_t, b_0))\right],$$

the average over the first $T$ steps of the expected payoffs of $\tilde\pi$ in $M$ from $s$
(`HistoryPolicy.expectedReward`).

Source: Brafman and Tennenholtz (2002), Section 2.1, p. 216: an MDP is a stochastic game in which
the adversary has a single action at each state. -/
theorem guaranteedValue_eq_agentMDP (s : S) (π : Policy S A B A) (T : ℕ+) :
    (∀ ρ : Policy S A B B, G.averageValue s π ρ T = G.guaranteedValue s π T) ∧
      G.guaranteedValue s π T =
        (∑ t ∈ Finset.range T,
          HistoryPolicy.expectedReward G.agentMDP G.agentMDP_stochastic (G.mdpPolicy π) s t) /
            (T : ℕ) := by
  have : Nonempty (Policy S A B B) := ⟨fun _ _ => PMF.pure default⟩
  have hU : G.guaranteedValue s π T =
      (∑ t ∈ Finset.range T,
        HistoryPolicy.expectedReward G.agentMDP G.agentMDP_stochastic (G.mdpPolicy π) s t) /
          (T : ℕ) := by
    simp only [guaranteedValue, averageValue_eq_agentMDP, ciInf_const]
  exact ⟨fun ρ => by rw [hU, averageValue_eq_agentMDP], hU⟩

end SingleAdversaryAction

-- The fixed-sum stochastic game of an MDP whose payoffs lie in `[0, rmax]`: the adversary has the
-- single action `()`, which changes neither the payoffs nor the transitions, and receives `rmax`
-- minus the agent's payoff.
def ofMDP (M : MDP S A ℝ) (hM : M.Stochastic) (rmax : ℝ)
    (hr : ∀ s a, M.reward s a ∈ Set.Icc 0 rmax) : FixedSumStochasticGame S A Unit where
  reward s ab := M.reward s ab.1
  prob s ab s' := M.prob s ab.1 s'
  adversaryReward s ab := rmax - M.reward s ab.1
  stochastic := ⟨fun s ab s' => hM.1 s ab.1 s', fun s ab => hM.2 s ab.1⟩
  fixedSum _ := ⟨rmax, fun _ => by ring⟩
  rmax := rmax
  reward_mem s ab := hr s ab.1
  adversaryReward_mem s ab := ⟨by linarith [(hr s ab.1).2], by linarith [(hr s ab.1).1]⟩

/-- **Every Markov decision process is a fixed-sum stochastic game with one adversary action.**
Let $M$ be a Markov decision process with finitely many states and actions, nonnegative transition
probabilities summing to $1$ from each state under each action, and payoffs in $[0, R]$. Let $G$
be the fixed-sum stochastic game `ofMDP` whose adversary has the single action `()`: the agent
receives the payoff of $M$, the adversary receives $R$ minus it, and the transitions are those of
$M$. Then the Markov decision process of the agent in $G$ (`agentMDP`) is $M$, and every
history-dependent policy $\sigma$ of $M$ with every action available is the policy `mdpPolicy`
induced by some agent policy $\pi$ of $G$; for every start state $s$ and horizon $T \ge 1$, every
adversary policy gives $\pi$ its guaranteed value $U(s, \pi, T)$, and $U(s, \pi, T)$ is the
average over the first $T$ steps of the expected payoffs of $\sigma$ in $M$ from $s$
(`HistoryPolicy.expectedReward`).

Source: Brafman and Tennenholtz (2002), Section 2.1, p. 216: an MDP is a stochastic game in which
the adversary has a single action at each state. -/
theorem exists_policy_ofMDP [Fintype A] [DecidableEq S] (M : MDP S A ℝ) (hM : M.Stochastic)
    (rmax : ℝ) (hr : ∀ s a, M.reward s a ∈ Set.Icc 0 rmax)
    (σ : HistoryPolicy (fun _ : S => (Set.univ : Set A))) :
    (ofMDP M hM rmax hr).agentMDP = M ∧
      ∃ π : Policy S A Unit A, (ofMDP M hM rmax hr).mdpPolicy π = σ ∧
        ∀ (s : S) (T : ℕ+),
          (∀ ρ : Policy S A Unit Unit, (ofMDP M hM rmax hr).averageValue s π ρ T =
            (ofMDP M hM rmax hr).guaranteedValue s π T) ∧
          (ofMDP M hM rmax hr).guaranteedValue s π T =
            (∑ t ∈ Finset.range T, HistoryPolicy.expectedReward M hM σ s t) / (T : ℕ) := by
  have hpol : (ofMDP M hM rmax hr).mdpPolicy
      (fun t h => σ.actionLaw t (dropAdversary t (forgetPayoffs t h))) = σ := by
    cases σ with
    | mk law hlaw =>
      simp only [mdpPolicy, forgetPayoffs_withPayoffs, dropAdversary_withDefault]
  refine ⟨rfl, fun t h => σ.actionLaw t (dropAdversary t (forgetPayoffs t h)), hpol,
    fun s T => ?_⟩
  obtain ⟨h1, h2⟩ := (ofMDP M hM rmax hr).guaranteedValue_eq_agentMDP s
    (fun t h => σ.actionLaw t (dropAdversary t (forgetPayoffs t h))) T
  refine ⟨h1, h2.trans ?_⟩
  rw [hpol]
  rfl

end FixedSumStochasticGame

end Cslib.Algorithms.Lean.MarkovDecision
