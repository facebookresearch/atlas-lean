/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Domains.Biology.Ecology.IndirectInvasionsRepeatedPrisonersDilemma
public import Mathlib.Computability.DFA

/-!
# Best responses to a finite automaton in the repeated prisoner's dilemma

A finite automaton over the actions `C` and `D` (a `DFA Bool Q`, with `true` for `C`) implements
a pure strategy of the repeated prisoner's dilemma (`automatonStrategy`): it reads the actions of
its co-player, starting from its initial state and moving along its transitions, and it
cooperates exactly in its accepting states. Against it, a co-player faces a deterministic Markov
decision process (`bestResponseMDP`) whose states are the automaton's states: in the state `q`,
the action `a` earns the stage payoff of `a` against the automaton's action in `q` and leads to
the state reached from `q` by reading `a`.

`best_response_value_iteration` states and proves the best responder of García and van Veelen
(2018), Section 5.2: value iteration for this decision process converges to its optimal value
`V*` from every start, geometrically from below when it starts below `V*`; the largest payoff of a
pure strategy against the automaton is `(1 - δ) V*(q₀)`, earned by playing an action that
maximizes the Bellman update at the automaton's current state; and both players using the
automaton's strategy is a Nash equilibrium exactly when its payoff against itself is
`(1 - δ) V*(q₀)`.

## Main definitions

* `automatonStrategy A`: the pure strategy of the finite automaton `A`.
* `bestResponseMDP R S T P A`: the decision problem of a co-player of `A`.

## Main results

* `best_response_value_iteration`: the statement above.

## Implementation notes

* The automaton of the source, with states `1, …, N_S`, initial state `1`, actions `λ_S` and
  transitions `μ_S` on the opponent's action, is the `DFA Bool Q` with the start `1`, the step
  `μ_S` and the accepting states `{i | λ_S(i) = C}`; its strategy cooperates after a history
  exactly when the automaton accepts the co-player's actions in it (`coActions`).
* `outcomeIndex a b` is the index of the outcome (`0 = CC`, `1 = CD`, `2 = DC`, `3 = DD`) of a
  round in which a player plays `a` and its co-player `b`, `stagePayoff R S T P a b` is the stage
  payoff `R`, `S`, `T` or `P` of the player, and `cooperates A q` records whether `q` is
  accepting.
* `responder A f` is the pure strategy of the co-player that plays `f q` whenever `A` is in the
  state `q`.
* Against the strategy of `A`, the play of a pure strategy follows the states of `A`
  (`play_automatonStrategy`, `stateAt_succ`), and each stage payoff is the action value of the
  decision process minus `δ` times the value of the next state (`payoffX_play_automatonStrategy`).
  The discounted sum telescopes (`sum_range_payoffX`), which bounds every payoff by
  `(1 - δ) V*(q₀)` and gives equality for a responder that maximizes the action values
  (`payoff_automatonStrategy_le_and_eq`).
* The Nash equilibria are those of the symmetric game of pure strategies with the normalized
  discounted payoff `payoff R S T P δ`, as in
  `Domains.Biology.Ecology.IndirectInvasionsRepeatedPrisonersDilemma`.

## References

* J. García and M. van Veelen, "No Strategy Can Win in the Repeated Prisoner's Dilemma: Linking
  Game Theory and Computer Simulations", Frontiers in Robotics and AI 5 (2018) 102, Section 5.2
  ("Verifying Nash equilibria": the automata, the system for `V*`, the best responder, Lemma 1
  and the claims that follow it); <https://doi.org/10.3389/frobt.2018.00102>.
-/

@[expose] public section

namespace Domains.Biology.Ecology.AutomatonBestResponse

open Finset Filter Topology
open Cslib.Algorithms.Lean.MarkovDecision
open MathlibExt.GameTheory MathlibExt.GameTheory.EvolutionaryGame
open Domains.Biology.Ecology.IteratedGameMeanDistribution
open Domains.Biology.Ecology.IteratedGamePureStrategy
open Domains.Biology.Ecology.IndirectInvasionsRepeatedPrisonersDilemma
open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted

/- The index of the outcome (`0 = CC`, `1 = CD`, `2 = DC`, `3 = DD`) of a round in which a player
cooperates exactly when `a` and its co-player cooperates exactly when `b`. -/
@[nolint docBlame]
def outcomeIndex (a b : Bool) : Fin 4 :=
  if a then (if b then 0 else 1) else (if b then 2 else 3)

/- The stage payoff of a player who cooperates exactly when `a` against a co-player who
cooperates exactly when `b`: `R`, `S`, `T` or `P`. -/
@[nolint docBlame]
def stagePayoff (R S T P : ℝ) (a b : Bool) : ℝ :=
  payoffX R S T P (outcomeIndex a b)

/- Whether the co-player cooperated in a round with the outcome `o`, read from the player's own
side: the outcomes `CC` and `DC`. -/
@[nolint docBlame]
def coplayerCoop (o : Fin 4) : Bool :=
  decide (o = 0 ∨ o = 2)

/- The co-player's actions in the history `h`, read from the player's own side, in order. -/
@[nolint docBlame]
def coActions {t : ℕ} (h : Fin t → Fin 4) : List Bool :=
  List.ofFn fun i => coplayerCoop (h i)

section Automaton

variable {Q : Type*} (A : DFA Bool Q)

/- Whether the automaton `A` cooperates in the state `q`: `q` is accepting. -/
@[nolint docBlame]
noncomputable def cooperates (q : Q) : Bool := by
  classical exact decide (q ∈ A.accept)

/-- **Strategy of an automaton in the repeated prisoner's dilemma.** For an automaton over the
actions $C$ and $D$ with initial state $q_0$, transitions $\mu(q, a)$ on the co-player's action
$a$ and a set of accepting states, the pure strategy that, in round $t$ after the history
$h$ of the outcomes of the earlier rounds read from its own side, cooperates exactly when the
automaton accepts the co-player's actions $b_0, \dots, b_{t-1}$ in $h$: when the state $q_t$
given by $q_{s+1} = \mu(q_s, b_s)$ for $s < t$ is accepting.

Source: introduced here, for the automata of J. García and M. van Veelen, Frontiers in Robotics
and AI 5 (2018) 102, Section 5.2, which are stated there with the states $1, \dots, N_S$ and the
initial state $1$, playing $\lambda_S(i)$ in the state $i$ and moving by $\mu_S$ on the
opponent's action; the accepting states are those with $\lambda_S(i) = C$. -/
noncomputable def automatonStrategy : PureStrategy :=
  ⟨ofAction fun _ h => coActions h ∈ A.accepts, isPure_ofAction _⟩

/- The pure strategy that, after every history read from its own side, plays `f q` for the state
`q` that `A` has reached as its co-player. -/
@[nolint docBlame]
noncomputable def responder (f : Q → Bool) : PureStrategy :=
  ⟨ofAction fun _ h => f (A.eval (coActions (Equiv.swap 1 2 ∘ h))) = true, isPure_ofAction _⟩

theorem cooperates_eq_true_iff (q : Q) : cooperates A q = true ↔ q ∈ A.accept := by
  classical
  unfold cooperates
  exact decide_eq_true_iff

end Automaton

/-- **Best-response decision problem against an automaton.** For real stage payoffs
$R, S, T, P$ and an automaton over the actions $C$ and $D$ with a set of states $Q$, transitions
$\mu(q, a)$ and a set of accepting states, in which it cooperates, the Markov decision process
with states $Q$ and actions $C$ and $D$ in which the action $a$ in the state $q$ earns
$\pi(a, \lambda(q))$ and leads to the state $\mu(q, a)$ with probability $1$. Here $\lambda(q)$ is
$C$ when $q$ is accepting and $D$ otherwise, and $\pi(a, b)$ is $R$, $S$, $T$ or $P$ when
$(a, b)$ is $(C, C)$, $(C, D)$, $(D, C)$ or $(D, D)$.

Source: J. García and M. van Veelen, Frontiers in Robotics and AI 5 (2018) 102, Section 5.2 (the
values of the states of an automaton to its opponent and the system they solve); the decision
process is derived here. -/
noncomputable def bestResponseMDP {Q : Type*} [DecidableEq Q] (R S T P : ℝ) (A : DFA Bool Q) :
    MDP Q Bool ℝ where
  reward q a := stagePayoff R S T P a (cooperates A q)
  prob q a q' := if q' = A.step q a then 1 else 0

section Lemmas

variable {Q : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Bool Q) {R S T P : ℝ}

/- The best-response decision process is stochastic. -/
theorem bestResponseMDP_stochastic (R S T P : ℝ) (A : DFA Bool Q) :
    (bestResponseMDP R S T P A).Stochastic := by
  refine ⟨fun q a q' => ?_, fun q a => ?_⟩
  · simp only [bestResponseMDP]
    split_ifs <;> norm_num
  · simp [bestResponseMDP]

/- The action values of the best-response decision process. -/
theorem qValue_bestResponseMDP (δ : ℝ) (V : Q → ℝ) (q : Q) (a : Bool) :
    qValue (bestResponseMDP R S T P A) δ V q a =
      stagePayoff R S T P a (cooperates A q) + δ * V (A.step q a) := by
  simp [qValue, bestResponseMDP]

end Lemmas

/-! ### The play against a finite automaton -/

section Play

variable {Q : Type*} (A : DFA Bool Q) (τ : PureStrategy)

/- The history of the first `t` rounds of the play of `τ` against the strategy of `A`. -/
@[nolint docBlame]
noncomputable def hist (t : ℕ) : Fin t → Fin 4 :=
  fun i => play τ.1 (automatonStrategy A).1 i

/- The state of `A` in round `t` of its play against `τ`. -/
@[nolint docBlame]
noncomputable def stateAt (t : ℕ) : Q :=
  A.eval (coActions (Equiv.swap 1 2 ∘ hist A τ t))

/- Whether `τ` cooperates in round `t` of its play against the strategy of `A`. -/
@[nolint docBlame]
noncomputable def actAt (t : ℕ) : Bool :=
  decide (τ.1.coop t (hist A τ t) = 1)

theorem coplayerCoop_swap_outcomeIndex (a b : Bool) :
    coplayerCoop (Equiv.swap 1 2 (outcomeIndex a b)) = a := by
  cases a <;> cases b <;> decide

/- Each round of the play of `τ` against the strategy of `A` has the outcome of `τ`'s action
against the action of `A` in its current state. -/
theorem play_automatonStrategy (t : ℕ) :
    play τ.1 (automatonStrategy A).1 t =
      outcomeIndex (actAt A τ t) (cooperates A (stateAt A τ t)) := by
  have hh : hist A τ t = fun i : Fin t => play τ.1 (automatonStrategy A).1 i := rfl
  have hA : (automatonStrategy A).1.coop t (Equiv.swap 1 2 ∘ hist A τ t) = 1 ↔
      cooperates A (stateAt A τ t) = true := by
    rw [cooperates_eq_true_iff]
    exact ofAction_coop_eq_one_iff
  rw [play_eq, ← hh]
  unfold outcome outcomeIndex actAt
  by_cases hτ : τ.1.coop t (hist A τ t) = 1 <;>
    by_cases hc : cooperates A (stateAt A τ t) = true <;>
    simp_all

theorem stateAt_zero : stateAt A τ 0 = A.start := by
  simp [stateAt, coActions, DFA.eval_nil]

/- The state of `A` moves along its transition on `τ`'s action. -/
theorem stateAt_succ (t : ℕ) :
    stateAt A τ (t + 1) = A.step (stateAt A τ t) (actAt A τ t) := by
  have h := play_automatonStrategy A τ t
  simp only [stateAt, coActions]
  rw [List.ofFn_succ', List.concat_eq_append, DFA.eval_append_singleton]
  congr 1
  simp only [Function.comp_apply, hist, Fin.val_last]
  rw [h, coplayerCoop_swap_outcomeIndex]

end Play

/- The stage payoffs are bounded. -/
private theorem abs_payoffX_le (R S T P : ℝ) (o : Fin 4) :
    |payoffX R S T P o| ≤ |R| + |S| + |T| + |P| := by
  fin_cases o <;> simp [payoffX] <;>
    linarith [abs_nonneg R, abs_nonneg S, abs_nonneg T, abs_nonneg P]

/- For `0 ≤ δ < 1`, the discounted stage payoffs of a play are summable. -/
private theorem summable_discounted {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (R S T P : ℝ)
    (o : ℕ → Fin 4) : Summable fun t => δ ^ t * payoffX R S T P (o t) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hδ0 hδ1).mul_left (|R| + |S| + |T| + |P|)) fun t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ0 t), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_payoffX_le R S T P (o t)) (pow_nonneg hδ0 t)

/-! ### The best responder -/

section BestResponder

variable {Q : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Bool Q) {R S T P δ : ℝ}

/- Each stage payoff of the play of `τ` against the strategy of `A` is an action value of the
best-response decision process minus `δ` times the value of the next state. -/
theorem payoffX_play_automatonStrategy (τ : PureStrategy) (V : Q → ℝ) (t : ℕ) :
    payoffX R S T P (play τ.1 (automatonStrategy A).1 t) =
      qValue (bestResponseMDP R S T P A) δ V (stateAt A τ t) (actAt A τ t) -
        δ * V (stateAt A τ (t + 1)) := by
  rw [qValue_bestResponseMDP, stateAt_succ, play_automatonStrategy]
  simp [stagePayoff]

/- The partial sums of the discounted stage payoffs of `τ` against the strategy of `A` are
`V(q₀) - δⁿ V(qₙ)` plus the discounted gaps between the action values and `V`. -/
theorem sum_range_payoffX (τ : PureStrategy) (V : Q → ℝ) (n : ℕ) :
    ∑ t ∈ range n, δ ^ t * payoffX R S T P (play τ.1 (automatonStrategy A).1 t) =
      V A.start - δ ^ n * V (stateAt A τ n) +
        ∑ t ∈ range n, δ ^ t *
          (qValue (bestResponseMDP R S T P A) δ V (stateAt A τ t) (actAt A τ t) -
            V (stateAt A τ t)) := by
  have h := sum_range_sub' (fun t => δ ^ t * V (stateAt A τ t)) n
  simp only [pow_zero, one_mul, stateAt_zero] at h
  rw [← h, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [payoffX_play_automatonStrategy A τ V t, pow_succ]
  ring

/- Every payoff against the strategy of `A` is at most `(1 - δ) V(q₀)` for a solution `V` of the
Bellman system, and a responder that maximizes the action values earns it. -/
theorem payoff_automatonStrategy_le_and_eq (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (V : Q → ℝ)
    (hV : bellman (bestResponseMDP R S T P A) δ V = V) :
    (∀ τ : PureStrategy, payoff R S T P δ τ (automatonStrategy A) ≤ (1 - δ) * V A.start) ∧
    ∀ f : Q → Bool, (∀ q a, stagePayoff R S T P a (cooperates A q) + δ * V (A.step q a) ≤
        stagePayoff R S T P (f q) (cooperates A q) + δ * V (A.step q (f q))) →
      payoff R S T P δ (responder A f) (automatonStrategy A) = (1 - δ) * V A.start := by
  have hqle : ∀ q a, qValue (bestResponseMDP R S T P A) δ V q a ≤ V q := fun q a => by
    conv_rhs => rw [← hV]
    exact le_sup' (qValue (bestResponseMDP R S T P A) δ V q) (mem_univ a)
  have hlim : ∀ τ : PureStrategy,
      Tendsto (fun n => V A.start - δ ^ n * V (stateAt A τ n)) atTop (𝓝 (V A.start)) := by
    intro τ
    have hC : Tendsto (fun n : ℕ => δ ^ n * ∑ q, |V q|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).mul_const (∑ q, |V q|)
    have h0 : Tendsto (fun n => δ ^ n * V (stateAt A τ n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) hC
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ0 n)]
      exact mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun q => |V q|) (fun _ _ => abs_nonneg _) (mem_univ _))
        (pow_nonneg hδ0 n)
    simpa using tendsto_const_nhds.sub h0
  have hsum : ∀ τ : PureStrategy, Tendsto
      (fun n => ∑ t ∈ range n, δ ^ t * payoffX R S T P (play τ.1 (automatonStrategy A).1 t))
      atTop (𝓝 (∑' t, δ ^ t * payoffX R S T P (play τ.1 (automatonStrategy A).1 t))) :=
    fun τ => (summable_discounted hδ0 hδ1 R S T P _).hasSum.tendsto_sum_nat
  refine ⟨fun τ => ?_, fun f hf => ?_⟩
  · rw [payoff_eq hδ0 hδ1]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    refine le_of_tendsto_of_tendsto' (hsum τ) (hlim τ) fun n => ?_
    rw [sum_range_payoffX A τ V n]
    have : ∑ t ∈ range n, δ ^ t * (qValue (bestResponseMDP R S T P A) δ V (stateAt A τ t)
        (actAt A τ t) - V (stateAt A τ t)) ≤ 0 := by
      refine sum_nonpos fun t _ => mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hδ0 t) ?_
      have := hqle (stateAt A τ t) (actAt A τ t)
      linarith
    linarith
  · rw [payoff_eq hδ0 hδ1]
    congr 1
    have hact : ∀ t, actAt A (responder A f) t = f (stateAt A (responder A f) t) := fun t => by
      have h1 : (responder A f).1.coop t (hist A (responder A f) t) = 1 ↔
          f (stateAt A (responder A f) t) = true :=
        ofAction_coop_eq_one_iff
      unfold actAt
      cases hft : f (stateAt A (responder A f) t) <;> simp_all
    have heq : ∀ q, qValue (bestResponseMDP R S T P A) δ V q (f q) = V q := fun q => by
      refine le_antisymm (hqle q (f q)) ?_
      conv_lhs => rw [← hV]
      refine sup'_le _ _ fun a _ => ?_
      rw [qValue_bestResponseMDP, qValue_bestResponseMDP]
      exact hf q a
    refine tendsto_nhds_unique (hsum _) ((hlim (responder A f)).congr fun n => ?_)
    rw [sum_range_payoffX A (responder A f) V n]
    simp [hact, heq]

end BestResponder

/- A finite automaton has a state. -/
theorem univ_nonempty_of_dfa {Q : Type*} [Fintype Q] (A : DFA Bool Q) :
    (univ : Finset Q).Nonempty :=
  ⟨A.start, mem_univ _⟩

/-- **Value iteration finds the best response to a finite automaton.** In the repeated prisoner's
dilemma, let $R, S, T, P$ be real stage payoffs, where $\pi(a, b)$ is $R$, $S$, $T$ or $P$ when
a player plays $a$ against $b$ and $(a, b)$ is $(C, C)$, $(C, D)$, $(D, C)$ or $(D, D)$; let
$0 \le \delta < 1$; and let $A$ be an automaton over the actions $C$ and $D$ with a finite set of
states $Q$, initial state $q_0$, transitions $\mu(q, a)$ on the co-player's action $a$, and the
action $\lambda(q)$, which is $C$ exactly in the accepting states. The strategy of $A$ cooperates
in round $t$ exactly when $\lambda(q_t) = C$, where $q_{s+1} = \mu(q_s, b_s)$ and $b_s$ is the
co-player's action in round $s$. A pure strategy earns the normalized discounted payoff
$(1 - \delta) \sum_{t \ge 0} \delta^t \pi_t$ of its stage payoffs $\pi_t$. Let $T_A$ be the
Bellman optimality operator of the co-player's decision problem,
$(T_A V)(q) = \max_{a \in \{C, D\}} \bigl(\pi(a, \lambda(q)) + \delta V(\mu(q, a))\bigr)$, and let
$V^*$ be its unique fixed point. Then:

1. $V^*$ solves the Bellman system $T_A V^* = V^*$, and $V^* \ge 0$ when $R, S, T, P \ge 0$.
2. For every $V_0 \le V^*$, the iterates $V_{n+1} = T_A V_n$ satisfy, for every $n$,
   $0 \le \max_q (V^*(q) - V_{n+1}(q)) \le \delta \max_q (V^*(q) - V_n(q))$ and
   $\max_q (V^*(q) - V_n(q)) \le \delta^n \max_q (V^*(q) - V_0(q))$; and from every $V_0$ the
   iterates converge to $V^*$.
3. The largest payoff of a pure strategy against the strategy of $A$ is
   $(1 - \delta) V^*(q_0)$. If $f(q)$ is an action maximizing
   $\pi(a, \lambda(q)) + \delta V^*(\mu(q, a))$ over $a$ in every state $q$, the pure strategy
   that plays $f(q)$ whenever $A$ is in the state $q$ earns it.
4. Both players using the strategy of $A$ is a Nash equilibrium of the symmetric game of pure
   strategies exactly when the payoff of this strategy against itself is
   $(1 - \delta) V^*(q_0)$.

Source: J. García and M. van Veelen, Frontiers in Robotics and AI 5 (2018) 102, Section 5.2, for
an automaton $S$ with states $1, \dots, N_S$ and initial state $1$ in the repeated prisoner's
dilemma of their Section 3.1, where $T > R > P > S$: the system for the values
$V^*_S$, the best responder started from values below $V^*_S$, Lemma 1 (the iteration converges
to $V^*_S$ when it starts below $V^*_S$ and $\delta \in [0, 1)$; its proof shows the contraction of
$\max_i (V^*_S(i) - V_{S,n}(i))$ by $\delta$), the remark that the start below $V^*_S$ is not
needed for convergence, the maximal payoff $(1 - \delta) V^*_S(1)$ with the optimal actions
$a^*_i$, and that $S$ is a Nash equilibrium if its payoff against itself equals the maximal
payoff. The existence and uniqueness of $V^*$, its sign, the geometric bound, the proofs of the
maximal payoff and of the convergence from every start, and the converse of the equilibrium test
are derived here. -/
theorem best_response_value_iteration {Q : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Bool Q)
    (R S T P : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    let M := bestResponseMDP R S T P A
    let V := optimalValue M δ (bestResponseMDP_stochastic R S T P A) hδ0 hδ1
    let gap : (Q → ℝ) → ℝ := fun W => univ.sup' (univ_nonempty_of_dfa A) fun q => V q - W q
    (bellman M δ V = V ∧ (0 ≤ R → 0 ≤ S → 0 ≤ T → 0 ≤ P → ∀ q, 0 ≤ V q)) ∧
    (∀ V₀ : Q → ℝ, V₀ ≤ V → ∀ n,
      (0 ≤ gap (valueIteration M δ (n + 1) V₀) ∧
        gap (valueIteration M δ (n + 1) V₀) ≤ δ * gap (valueIteration M δ n V₀)) ∧
      gap (valueIteration M δ n V₀) ≤ δ ^ n * gap V₀) ∧
    (∀ V₀ : Q → ℝ, Tendsto (fun n => valueIteration M δ n V₀) atTop (𝓝 V)) ∧
    (IsGreatest (Set.range fun τ : PureStrategy => payoff R S T P δ τ (automatonStrategy A))
        ((1 - δ) * V A.start) ∧
      ∀ f : Q → Bool, (∀ q a, stagePayoff R S T P a (cooperates A q) + δ * V (A.step q a) ≤
          stagePayoff R S T P (f q) (cooperates A q) + δ * V (A.step q (f q))) →
        payoff R S T P δ (responder A f) (automatonStrategy A) = (1 - δ) * V A.start) ∧
    ((symmetricGame (payoff R S T P δ)).IsNash (fun _ => automatonStrategy A) ↔
      payoff R S T P δ (automatonStrategy A) (automatonStrategy A) = (1 - δ) * V A.start) := by
  intro M V gap
  have hM := bestResponseMDP_stochastic R S T P A
  have hfix : bellman M δ V = V := bellman_optimalValue hM hδ0 hδ1
  have hVI : ∀ n W, valueIteration M δ (n + 1) W = bellman M δ (valueIteration M δ n W) :=
    fun n W => Function.iterate_succ_apply' _ n W
  -- the iterates stay below `V` when they start below it
  have hbelow : ∀ V₀ : Q → ℝ, V₀ ≤ V → ∀ n, valueIteration M δ n V₀ ≤ V := by
    intro V₀ h n
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [hVI, ← hfix]
      exact bellman_mono hM hδ0 ih
  have hgap_nonneg : ∀ W : Q → ℝ, W ≤ V → 0 ≤ gap W := fun W hW =>
    le_trans (sub_nonneg.2 (hW A.start)) (le_sup' (fun q => V q - W q) (mem_univ A.start))
  -- the gap contracts by `δ`
  have hcontract : ∀ W : Q → ℝ, W ≤ V → gap (bellman M δ W) ≤ δ * gap W := by
    intro W hW
    have hdist : dist V W ≤ gap W := by
      refine (dist_pi_le_iff (hgap_nonneg W hW)).2 fun q => ?_
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hW q))]
      exact le_sup' (fun q => V q - W q) (mem_univ q)
    have hlip := (bellman_contracting hM hδ0 hδ1).dist_le_mul V W
    rw [Real.coe_toNNReal δ hδ0] at hlip
    refine sup'_le _ _ fun q _ => ?_
    calc V q - bellman M δ W q = bellman M δ V q - bellman M δ W q := by rw [hfix]
      _ ≤ dist (bellman M δ V q) (bellman M δ W q) := by
          rw [Real.dist_eq]; exact le_abs_self _
      _ ≤ dist (bellman M δ V) (bellman M δ W) := dist_le_pi_dist _ _ q
      _ ≤ δ * dist V W := hlip
      _ ≤ δ * gap W := mul_le_mul_of_nonneg_left hdist hδ0
  obtain ⟨hle, heq⟩ := payoff_automatonStrategy_le_and_eq A hδ0 hδ1 V hfix
  -- an action maximizing the action values in every state
  set g : Q → Bool := fun q => decide
    (stagePayoff R S T P false (cooperates A q) + δ * V (A.step q false) ≤
      stagePayoff R S T P true (cooperates A q) + δ * V (A.step q true)) with hg
  have hgmax : ∀ q a, stagePayoff R S T P a (cooperates A q) + δ * V (A.step q a) ≤
      stagePayoff R S T P (g q) (cooperates A q) + δ * V (A.step q (g q)) := by
    intro q a
    by_cases h : stagePayoff R S T P false (cooperates A q) + δ * V (A.step q false) ≤
        stagePayoff R S T P true (cooperates A q) + δ * V (A.step q true)
    · have hgq : g q = true := by simp [hg, h]
      rw [hgq]
      cases a
      · exact h
      · exact le_rfl
    · have hgq : g q = false := by simp [hg, h]
      rw [hgq]
      cases a
      · exact le_rfl
      · exact (not_le.1 h).le
  have hgreatest : IsGreatest
      (Set.range fun τ : PureStrategy => payoff R S T P δ τ (automatonStrategy A))
      ((1 - δ) * V A.start) :=
    ⟨⟨responder A g, heq g hgmax⟩, by
      rintro x ⟨τ, rfl⟩
      exact hle τ⟩
  refine ⟨⟨hfix, fun hR hS _ _ q => ?_⟩, fun V₀ h n => ⟨⟨?_, ?_⟩, ?_⟩,
    fun V₀ => tendsto_valueIteration hM hδ0 hδ1 V₀, ⟨hgreatest, heq⟩, ?_⟩
  · -- the iterates from `0` stay nonnegative, so their limit is nonnegative
    have hnn : ∀ n, 0 ≤ valueIteration M δ n 0 := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        intro q'
        rw [hVI]
        refine le_trans ?_ (le_sup' (qValue M δ (valueIteration M δ n 0) q') (mem_univ true))
        rw [qValue_bestResponseMDP]
        have hπ : 0 ≤ stagePayoff R S T P true (cooperates A q') := by
          cases cooperates A q' <;> simp [stagePayoff, outcomeIndex, payoffX, hR, hS]
        exact add_nonneg hπ (mul_nonneg hδ0 (ih _))
    have ht := tendsto_valueIteration hM hδ0 hδ1 (0 : Q → ℝ)
    exact ge_of_tendsto' ((continuous_apply q).continuousAt.tendsto.comp ht) fun n => hnn n q
  · exact hgap_nonneg _ (hbelow V₀ h (n + 1))
  · rw [hVI]
    exact hcontract _ (hbelow V₀ h n)
  · induction n with
    | zero => simp [valueIteration]
    | succ n ih =>
      calc gap (valueIteration M δ (n + 1) V₀) ≤ δ * gap (valueIteration M δ n V₀) := by
            rw [hVI]; exact hcontract _ (hbelow V₀ h n)
        _ ≤ δ * (δ ^ n * gap V₀) := mul_le_mul_of_nonneg_left ih hδ0
        _ = δ ^ (n + 1) * gap V₀ := by ring
  · rw [symmetricGame_isNash_iff]
    constructor
    · intro hN
      refine le_antisymm (hle _) ?_
      rw [← heq g hgmax]
      exact hN _
    · intro hS τ
      rw [hS]
      exact hle τ

end Domains.Biology.Ecology.AutomatonBestResponse
