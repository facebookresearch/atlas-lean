/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.MeanPayoffMode
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Function.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.WithBot
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import CSLibExt.Computability.Games.MeanPayoffDeterminacy
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Turn-based limit-average games have Nash equilibria

This module holds the model of concurrent limit-average games (`ConcurrentGame`,
`limitAveragePayoff`, randomized history-dependent `Strategy`, the play measure
`inducedMeasure`, `expectedPayoff` and `IsNashEquilibrium`) and proves that every turn-based game
has a Nash equilibrium from every initial state.

## Main results

* `Cslib.ConcurrentLimitAverageWanted.turnBased_hasNashEquilibrium`: every turn-based concurrent
  limit-average game has a Nash equilibrium from every initial state.

## Implementation notes

* The equilibrium is a pure threat profile. For each player `i`, the zero-sum game in which `i`
  maximizes its limit-average reward at the states it controls and the other players minimize it
  at the other states is a mean-payoff game on the arena whose edges are the legal joint actions,
  so it has values and positional optimal strategies
  (`Cslib.Games.Arena.exists_positional_optimal`).
* The profile follows the play in which the controller of each state plays its optimal strategy
  in its own game. Only the controller of a state can deviate there, since the other players have
  a single action. After the first deviation, the other players play the minimizing strategy of
  the deviator's game. The value of the deviator at each state of the equilibrium play is at most
  its equilibrium payoff, its own move does not increase its value
  (`Cslib.Games.Arena.value_target_le_of_owner_even`), and the punishment keeps its upper mean
  payoff at most its value, so no deviation pays.
* Almost every trajectory of the play measure starts at the initial state and takes at each step
  an action profile of positive probability. Against a pure profile this pins down the
  trajectory, up to the deviator's actions. The limit-average payoff is measurable and bounded,
  so expected payoffs compare as the payoffs of almost every trajectory do.

## References

* M. Ummels and D. Wojtczak, "The complexity of Nash equilibria in limit-average games", in
  CONCUR 2011, LNCS 6901, pp. 482-496, Springer, 2011, numbering of arXiv:1109.6220v1: §3, which
  credits the existence of Nash equilibria in turn-based games to F. Thuijsman and
  T. E. S. Raghavan, "Perfect information stochastic games and related classes", International
  Journal of Game Theory 26 (1997), 403–408; and §6, Proposition 15 (positional punishing
  profiles from a turn-based two-player zero-sum game) and Lemma 16 (pure equilibria that follow
  a play and punish the first deviation).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.ConcurrentLimitAverageWanted

universe u

open MeasureTheory ProbabilityTheory

open scoped ENNReal MeasureTheory

/-!
### Concurrent limit-average games and their Nash equilibria

A concurrent game has finite nonempty sets of players and states, finite
actions, a deterministic transition on joint actions, and rational state
rewards. All players move simultaneously; a play records states and legal
joint actions with successive states linked by the transition. Each player's
limit-average payoff is the liminf of the Cesàro averages of her rewards. A
randomized strategy maps histories to distributions on the available actions.
A profile and an initial state induce a probability measure on infinite plays
(Ionescu-Tulcea, from one-step kernels weighting each successor by the
product of the players' strategy probabilities), and each player's expected
payoff is the integral of her limit-average payoff against that measure. A
Nash equilibrium has no improving unilateral deviation. NE asks for an
equilibrium with expected payoffs between thresholds; PureNE asks for a pure
one. Every turn-based game has a Nash equilibrium.

Finiteness and nonemptiness of players, states and actions are `Fintype` and
`Nonempty` instances on the expected-payoff construction, following the
source; `DecidableEq` on players and states is the accompanying effectiveness
condition on these finite types. In a terminal-reward game a play entering a
terminal state pays that state's rewards, otherwise it pays zero. The
two-player zero-sum turn-based case is the mean-payoff game.
-/

/-- A concurrent game: for each player and state a nonempty finite set of available actions, a
deterministic next state for each joint action profile, and a rational reward for each player
in each state. -/
structure ConcurrentGame (Player State Act : Type*) where
  /-- Actions available to player `i` in state `s`. -/
  actions : Player → State → Finset Act
  /-- Every action set is nonempty. -/
  actions_nonempty : ∀ i s, (actions i s).Nonempty
  /-- Deterministic next state for a joint action. -/
  trans : State → (Player → Act) → State
  /-- Rational reward of each player in each state. -/
  reward : Player → State → ℚ

/-- A joint action is legal in `s` when each component is available. -/
def IsLegal {Player State Act : Type*} (G : ConcurrentGame Player State Act)
    (s : State) (a : Player → Act) : Prop :=
  ∀ i : Player, a i ∈ G.actions i s

/-- State `s` is controlled by `i` when all others have exactly one action. -/
def IsControlled {Player State Act : Type*} (G : ConcurrentGame Player State Act)
    (s : State) (i : Player) : Prop :=
  ∀ j : Player, j ≠ i → (G.actions j s).card = 1

/-- A game is turn-based when each state is controlled by some player. -/
def IsTurnBased {Player State Act : Type*} (G : ConcurrentGame Player State Act) :
    Prop :=
  ∀ s : State, ∃ i : Player, IsControlled G s i

/-- A play interleaves legal joint actions with the transition steps. -/
def IsPlay {Player State Act : Type*} (G : ConcurrentGame Player State Act)
    (states : ℕ → State) (acts : ℕ → (Player → Act)) : Prop :=
  ∀ j : ℕ, IsLegal G (states j) (acts j) ∧
    G.trans (states j) (acts j) = states (j + 1)

/-- Limit-average payoff of a state sequence `s₀ s₁ …` for player `i`: the liminf over `n` of
`(1/n) ∑_(j<n) r_i(s_j)`, the average of the first `n` rewards.

Averages are in `ℝ` with rewards coerced; the `n = 0` average is `0` and the
liminf is in `EReal`. -/
noncomputable def limitAveragePayoff {Player State Act : Type*}
    (G : ConcurrentGame Player State Act) (i : Player)
    (states : ℕ → State) : EReal :=
  Filter.liminf (fun n : ℕ =>
    ((if n = 0 then 0 else
      (∑ j ∈ Finset.range n, (G.reward i (states j) : ℝ)) / (n : ℝ) : ℝ) : EReal))
    Filter.atTop

/-- A state is terminal when every legal profile loops back to it. -/
def IsTerminal {Player State Act : Type*} (G : ConcurrentGame Player State Act)
    (s : State) : Prop :=
  ∀ a : Player → Act, IsLegal G s a → G.trans s a = s

/-- Terminal-reward games pay nonzero rewards only at terminal states. -/
def IsTerminalReward {Player State Act : Type*}
    (G : ConcurrentGame Player State Act) : Prop :=
  ∀ i : Player, ∀ s : State, G.reward i s ≠ 0 → IsTerminal G s

/-- A history lists past state-profile pairs and ends in a state. -/
abbrev History (Player State Act : Type*) :=
  List (State × (Player → Act)) × State

/-- A randomized strategy of player `i` assigns to each history a probability distribution on
actions that gives probability zero to the actions not available to `i` in the history's last
state. -/
structure Strategy (Player State Act : Type*) [Fintype Act]
    (G : ConcurrentGame Player State Act) (i : Player) where
  /-- Probability assigned to each action after history `h`. -/
  prob : History Player State Act → Act → ℝ
  /-- Probabilities are nonnegative. -/
  nonneg : ∀ h a, 0 ≤ prob h a
  /-- Unavailable actions get probability zero. -/
  support : ∀ h a, a ∉ G.actions i h.2 → prob h a = 0
  /-- Probabilities over all actions sum to one. -/
  total : ∀ h, ∑ a, prob h a = 1

/-- A strategy is pure when each history concentrates on a single action. -/
def IsPureStrategy {Player State Act : Type*} [Fintype Act]
    (G : ConcurrentGame Player State Act) (i : Player)
    (σ : Strategy Player State Act G i) : Prop :=
  ∀ h : History Player State Act, ∃ a : Act,
    a ∈ G.actions i h.2 ∧ σ.prob h a = 1 ∧
      ∀ b : Act, b ≠ a → σ.prob h b = 0

/-- The step space of a play at time `n`: the initial state at time `0`, and
the action profile together with the next state afterwards. -/
def StepSpace (Player State Act : Type u) : ℕ → Type u
  | 0 => State
  | _ + 1 => (Player → Act) × State

instance instMeasStep {Player State Act : Type u} (n : ℕ) :
    MeasurableSpace (StepSpace Player State Act n) := ⊤

instance instFinStep {Player State Act : Type u} [Fintype Player] [Fintype State]
    [Fintype Act] [DecidableEq Player] (n : ℕ) :
    Fintype (StepSpace Player State Act n) := by
  cases n with
  | zero => change Fintype State; infer_instance
  | succ m => change Fintype ((Player → Act) × State); infer_instance

instance instMSCSstep {Player State Act : Type u} (n : ℕ) :
    MeasurableSingletonClass (StepSpace Player State Act n) where
  measurableSet_singleton _ := True.intro

/-- The state at time `j` read off a finite past. -/
def pastState {Player State Act : Type u} {n : ℕ}
    (x : Π i : Finset.Iic n, StepSpace Player State Act i)
    (j : ℕ) (hj : j ≤ n) : State :=
  match j, hj with
  | 0, _ => x ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩
  | j' + 1, hj => (x ⟨j' + 1, Finset.mem_Iic.mpr hj⟩).2

/-- The action profile at time `j` read off a finite past. -/
def pastAct {Player State Act : Type u} {n : ℕ}
    (x : Π i : Finset.Iic n, StepSpace Player State Act i)
    (j : ℕ) (hj : j < n) : Player → Act :=
  (x ⟨j + 1, Finset.mem_Iic.mpr (by omega)⟩).1

/-- The history determined by a finite past: the state-profile pairs before
time `n`, ending in the current state. -/
def histOf {Player State Act : Type u} {n : ℕ}
    (x : Π i : Finset.Iic n, StepSpace Player State Act i) :
    History Player State Act :=
  ((List.finRange n).map
    (fun j : Fin n => (pastState x j j.2.le, pastAct x j j.2)),
    pastState x n le_rfl)

/-- Cylinder weight of the next step given a finite past: the product of the
players' strategy probabilities when the next state follows the deterministic
transition, and zero otherwise. Players randomize independently. Computing a single weight
does not require enumerating the state space or comparing players for equality.

Sources: Ummels and Wojtczak, *The complexity of Nash equilibria in limit-average games*,
arXiv:1109.6220v1, §2, pp. 5–6. -/
noncomputable def stepWeight {Player State Act : Type u} [Fintype Player]
    [Fintype Act] [DecidableEq State]
    (G : ConcurrentGame Player State Act)
    (σ : ∀ i : Player, Strategy Player State Act G i)
    {n : ℕ} (x : Π i : Finset.Iic n, StepSpace Player State Act i)
    (p : StepSpace Player State Act (n + 1)) : ℝ≥0∞ :=
  if p.2 = G.trans (pastState x n le_rfl) p.1 then
    ∏ i, ENNReal.ofReal ((σ i).prob (histOf x) (p.1 i))
  else 0

/-- The one-step kernel: given the past, the next action profile is drawn from
the independent product of the strategies and the next state follows the
deterministic transition. -/
noncomputable def stepKernel {Player State Act : Type u} [Fintype Player]
    [Fintype State] [Fintype Act] [DecidableEq Player] [DecidableEq State]
    (G : ConcurrentGame Player State Act)
    (σ : ∀ i : Player, Strategy Player State Act G i) (n : ℕ) :
    Kernel (Π i : Finset.Iic n, StepSpace Player State Act i)
      (StepSpace Player State Act (n + 1)) where
  toFun x := Measure.sum fun p => stepWeight G σ x p • Measure.dirac p
  measurable' := Measurable.of_discrete

/-- Each one-step kernel is Markov: the cylinder weights sum to one for each past.
This normalization does not require separate nonemptiness hypotheses.

Sources: Ummels and Wojtczak, *The complexity of Nash equilibria in limit-average games*,
arXiv:1109.6220v1, §2, pp. 5–6 (independent randomization). -/
noncomputable instance instMarkovStep {Player State Act : Type u}
    [Fintype Player] [Fintype State]
    [Fintype Act] [DecidableEq Player] [DecidableEq State]
    (G : ConcurrentGame Player State Act)
    (σ : ∀ i : Player, Strategy Player State Act G i) (n : ℕ) :
    IsMarkovKernel (stepKernel G σ n) where
  isProbabilityMeasure x := by
    refine HasSum.isProbabilityMeasure_sum_dirac_ennreal ?_
    have h1 : ∑ p, stepWeight G σ x p = 1 := by
      rw [show (∑ p, stepWeight G σ x p)
          = ∑ p : (Player → Act) × State,
            (if p.2 = G.trans (pastState x n le_rfl) p.1 then
              ∏ i, ENNReal.ofReal ((σ i).prob (histOf x) (p.1 i)) else 0) from rfl]
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_ite_eq' Finset.univ _ _]
      simp only [Finset.mem_univ, ite_true]
      rw [← Fintype.piFinset_univ]
      have hpi : (∑ f ∈ Fintype.piFinset (fun _ : Player => Finset.univ),
            ∏ i, ENNReal.ofReal ((σ i).prob (histOf x) (f i)))
          = ∏ i, ∑ _j ∈ Finset.univ,
            ENNReal.ofReal ((σ i).prob (histOf x) _j) :=
        Finset.sum_prod_piFinset (Finset.univ : Finset Act)
          (fun i a => ENNReal.ofReal ((σ i).prob (histOf x) a))
      rw [hpi]
      simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => (σ _).nonneg _ a)]
      simp only [(fun i => (σ i).total (histOf x)), ENNReal.ofReal_one,
        Finset.prod_const_one]
    rw [← h1]
    exact hasSum_fintype _ _

/-- The probability measure on infinite plays induced by a profile and an
initial state, by the Ionescu-Tulcea theorem. The nonempty player and state sets are retained
as hypotheses of the source's game model; the measure construction itself does not need them.

Sources: Ummels and Wojtczak, *The complexity of Nash equilibria in limit-average games*,
arXiv:1109.6220v1, §2, pp. 4–6. -/
noncomputable def inducedMeasure {Player State Act : Type u}
    [Fintype Player] [_players : Nonempty Player] [Fintype State] [_states : Nonempty State]
    [Fintype Act] [DecidableEq Player] [DecidableEq State]
    (G : ConcurrentGame Player State Act)
    (σ : ∀ i : Player, Strategy Player State Act G i) (s0 : State) :
    Measure (Π n, StepSpace Player State Act n) :=
  Kernel.trajMeasure (Measure.dirac s0) (stepKernel G σ)

/-- The state sequence of an infinite trajectory. -/
def trajStates {Player State Act : Type u}
    (x : Π n, StepSpace Player State Act n) : ℕ → State
  | 0 => x 0
  | n + 1 => (x (n + 1)).2

/-- Expected limit-average payoff of player `i` from `s0` under profile `σ`:
the integral of the limit-average payoff against the induced play measure.
Players and states form finite nonempty sets and the actions a finite set. -/
noncomputable def expectedPayoff {Player State Act : Type u}
    [Fintype Player] [Nonempty Player] [Fintype State] [Nonempty State]
    [Fintype Act] [DecidableEq Player] [DecidableEq State]
    (G : ConcurrentGame Player State Act)
    (σ : ∀ i : Player, Strategy Player State Act G i)
    (s0 : State) (i : Player) : ℝ :=
  ∫ x, (limitAveragePayoff G i (trajStates x)).toReal ∂(inducedMeasure G σ s0)

/-- A Nash equilibrium from the initial state `s0` has no improving unilateral deviation. -/
def IsNashEquilibrium {Player State Act : Type u} [Fintype Player]
    [Nonempty Player] [Fintype State] [Nonempty State] [Fintype Act]
    [DecidableEq Player] [DecidableEq State]
    (G : ConcurrentGame Player State Act)
    (σ : ∀ i : Player, Strategy Player State Act G i)
    (s0 : State) : Prop :=
  ∀ i : Player, ∀ τ : Strategy Player State Act G i,
    ((expectedPayoff G (Function.update σ i τ) s0 i : ℝ) : EReal)
      ≤ ((expectedPayoff G σ s0 i : ℝ) : EReal)

/-- Thresholds in `ℚ ∪ {±∞}` embedded into `EReal` for comparison. -/
noncomputable def thresholdToEReal (t : WithBot (WithTop ℚ)) : EReal :=
  WithBot.recBotCoe (⊥ : EReal)
    (fun s : WithTop ℚ =>
      WithTop.recTopCoe (⊤ : EReal) (fun q : ℚ => ↑((q : ℚ) : ℝ)) s) t

/-- NE: a Nash equilibrium from the initial state `s0` with expected payoffs between thresholds. -/
def HasNEBetween {Player State Act : Type u} [Fintype Player] [Nonempty Player]
    [Fintype State] [Nonempty State] [Fintype Act] [DecidableEq Player]
    [DecidableEq State]
    (G : ConcurrentGame Player State Act)
    (s0 : State) (x y : Player → WithBot (WithTop ℚ)) : Prop :=
  ∃ σ : ∀ i : Player, Strategy Player State Act G i,
    IsNashEquilibrium G σ s0 ∧
      ∀ i : Player, thresholdToEReal (x i)
        ≤ ((expectedPayoff G σ s0 i : ℝ) : EReal) ∧
        ((expectedPayoff G σ s0 i : ℝ) : EReal) ≤ thresholdToEReal (y i)

/-- Pure NE: a pure Nash equilibrium from the initial state `s0` whose expected payoffs lie between
the thresholds. -/
def HasPureNEBetween {Player State Act : Type u} [Fintype Player]
    [Nonempty Player] [Fintype State] [Nonempty State] [Fintype Act]
    [DecidableEq Player] [DecidableEq State]
    (G : ConcurrentGame Player State Act)
    (s0 : State) (x y : Player → WithBot (WithTop ℚ)) : Prop :=
  ∃ σ : ∀ i : Player, Strategy Player State Act G i,
    (∀ i : Player, IsPureStrategy G i (σ i)) ∧
      IsNashEquilibrium G σ s0 ∧
        ∀ i : Player, thresholdToEReal (x i)
          ≤ ((expectedPayoff G σ s0 i : ℝ) : EReal) ∧
          ((expectedPayoff G σ s0 i : ℝ) : EReal) ≤ thresholdToEReal (y i)


/-! ### Support of the play measure -/

section Support

variable {Player State Act : Type u}

/-- The action profile at time `n` of an infinite trajectory. -/
private def trajActs (x : Π n, StepSpace Player State Act n) (n : ℕ) : Player → Act :=
  (x (n + 1)).1

private theorem pastState_frestrictLe (x : Π n, StepSpace Player State Act n) {n j : ℕ}
    (hj : j ≤ n) : pastState (Preorder.frestrictLe n x) j hj = trajStates x j := by
  cases j <;> rfl

private theorem histOf_frestrictLe (x : Π n, StepSpace Player State Act n) (n : ℕ) :
    histOf (Preorder.frestrictLe n x) =
      ((List.finRange n).map fun j : Fin n => (trajStates x j, trajActs x j),
        trajStates x n) := by
  unfold histOf
  rw [pastState_frestrictLe]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [pastState_frestrictLe]
  rfl

/-- Every action of positive probability is available. -/
private theorem mem_actions_of_prob_pos [Fintype Act] {G : ConcurrentGame Player State Act}
    {i : Player} (σ : Strategy Player State Act G i) {h : History Player State Act} {a : Act}
    (ha : 0 < σ.prob h a) : a ∈ G.actions i h.2 := by
  by_contra hn
  rw [σ.support h a hn] at ha
  exact lt_irrefl 0 ha

variable [Fintype Player] [Fintype State] [Fintype Act] [DecidableEq Player] [DecidableEq State]

omit [Fintype State] [DecidableEq Player] in
private theorem of_stepWeight_ne_zero {G : ConcurrentGame Player State Act}
    {σ : ∀ i : Player, Strategy Player State Act G i} {n : ℕ}
    {y : Π i : Finset.Iic n, StepSpace Player State Act i}
    {p : StepSpace Player State Act (n + 1)} (h : stepWeight G σ y p ≠ 0) :
    p.2 = G.trans (pastState y n le_rfl) p.1 ∧ ∀ i, 0 < (σ i).prob (histOf y) (p.1 i) := by
  unfold stepWeight at h
  split_ifs at h with h1
  · refine ⟨h1, fun i => ?_⟩
    have := (Finset.prod_ne_zero_iff.mp h) i (Finset.mem_univ i)
    rwa [Ne, ENNReal.ofReal_eq_zero, not_le] at this
  · exact absurd rfl h

variable [Nonempty Player] [Nonempty State]

/-- The law of trajectories from a fixed initial state has total mass one.

Sources: Ummels and Wojtczak, *The complexity of Nash equilibria in limit-average games*,
arXiv:1109.6220v1, §2, pp. 5–6 (the probability measure induced by a strategy profile). -/
instance instIsProbabilityMeasureInducedMeasure (G : ConcurrentGame Player State Act)
    (σ : ∀ i : Player, Strategy Player State Act G i) (s0 : State) :
    IsProbabilityMeasure (inducedMeasure G σ s0) := by
  have : ∀ n, IsMarkovKernel (stepKernel G σ n) := fun n => instMarkovStep G σ n
  have : IsProbabilityMeasure (Measure.dirac (α := StepSpace Player State Act 0) s0) :=
    Measure.dirac.isProbabilityMeasure
  unfold inducedMeasure
  infer_instance

private theorem inducedMeasure_map_zero (G : ConcurrentGame Player State Act)
    (σ : ∀ i : Player, Strategy Player State Act G i) (s0 : State) :
    (inducedMeasure G σ s0).map (fun x => x 0) =
      (Measure.dirac s0 : Measure (StepSpace Player State Act 0)) := by
  have h_decomp : (fun x : (Π n, StepSpace Player State Act n) => x 0) =
      (MeasurableEquiv.piUnique
        (fun i : ↥(Finset.Iic (0 : ℕ)) => StepSpace Player State Act i)) ∘
        (Preorder.frestrictLe 0) := by
    ext x; rfl
  rw [h_decomp, ← Measure.map_map (MeasurableEquiv.piUnique
      (fun i : ↥(Finset.Iic (0 : ℕ)) => StepSpace Player State Act i)).measurable
    (Preorder.measurable_frestrictLe 0)]
  unfold inducedMeasure Kernel.trajMeasure
  rw [Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp, Measure.map_map
      (MeasurableEquiv.piUnique
        (fun i : ↥(Finset.Iic (0 : ℕ)) => StepSpace Player State Act i)).measurable
      (MeasurableEquiv.piUnique
        (fun i : ↥(Finset.Iic (0 : ℕ)) => StepSpace Player State Act i)).symm.measurable,
    MeasurableEquiv.self_comp_symm, Measure.map_id]

private theorem ae_start (G : ConcurrentGame Player State Act)
    (σ : ∀ i : Player, Strategy Player State Act G i) (s0 : State) :
    ∀ᵐ x ∂inducedMeasure G σ s0, trajStates x 0 = s0 := by
  rw [ae_iff]
  have : {x : Π n, StepSpace Player State Act n | ¬ trajStates x 0 = s0} =
      (fun x => x 0) ⁻¹' {s : StepSpace Player State Act 0 | s ≠ s0} := rfl
  rw [this, ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
    inducedMeasure_map_zero]
  refine (Measure.dirac_apply' (α := StepSpace Player State Act 0) s0
    MeasurableSet.of_discrete).trans ?_
  have hmem : s0 ∉ {s : StepSpace Player State Act 0 | s ≠ s0} := fun h => h rfl
  exact Set.indicator_of_notMem hmem _

private theorem ae_stepWeight (G : ConcurrentGame Player State Act)
    (σ : ∀ i : Player, Strategy Player State Act G i) (s0 : State) :
    ∀ᵐ x ∂inducedMeasure G σ s0, ∀ n,
      stepWeight G σ (Preorder.frestrictLe n x) (x (n + 1)) ≠ 0 := by
  have : ∀ n, IsMarkovKernel (stepKernel G σ n) := fun n => instMarkovStep G σ n
  have : IsProbabilityMeasure (Measure.dirac (α := StepSpace Player State Act 0) s0) :=
    Measure.dirac.isProbabilityMeasure
  refine ae_all_iff.2 fun n => ?_
  have hpair : Measurable fun x : (Π n, StepSpace Player State Act n) =>
      (Preorder.frestrictLe n x, x (n + 1)) :=
    (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply _)
  let D : Set ((Π i : Finset.Iic n, StepSpace Player State Act i) ×
      StepSpace Player State Act (n + 1)) := {p | stepWeight G σ p.1 p.2 = 0}
  have hD : MeasurableSet D := MeasurableSet.of_discrete
  rw [ae_iff]
  simp only [ne_eq, not_not]
  change inducedMeasure G σ s0 ((fun x => (Preorder.frestrictLe n x, x (n + 1))) ⁻¹' D) = 0
  rw [← Measure.map_apply hpair hD]
  unfold inducedMeasure
  rw [← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    Measure.compProd_apply hD]
  refine (lintegral_congr fun y => ?_).trans lintegral_zero
  change (Measure.sum fun p => stepWeight G σ y p • Measure.dirac p) (Prod.mk y ⁻¹' D) = 0
  rw [Measure.sum_apply _ MeasurableSet.of_discrete]
  refine tsum_eq_zero_iff.mpr fun p => ?_
  rw [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    smul_eq_mul]
  by_cases hp : stepWeight G σ y p = 0
  · simp [hp]
  · simp [Set.indicator, D, hp]

/-- Almost every trajectory starts at `s0`, follows the transition, and at each step has an
action profile of positive probability under the profile. -/
private theorem ae_good (G : ConcurrentGame Player State Act)
    (σ : ∀ i : Player, Strategy Player State Act G i) (s0 : State) :
    ∀ᵐ x ∂inducedMeasure G σ s0, trajStates x 0 = s0 ∧ ∀ n,
      trajStates x (n + 1) = G.trans (trajStates x n) (trajActs x n) ∧
      ∀ i, 0 < (σ i).prob (histOf (Preorder.frestrictLe n x)) (trajActs x n i) := by
  filter_upwards [ae_start G σ s0, ae_stepWeight G σ s0] with x h0 hw
  refine ⟨h0, fun n => ?_⟩
  obtain ⟨h1, h2⟩ := of_stepWeight_ne_zero (hw n)
  refine ⟨?_, h2⟩
  rw [pastState_frestrictLe] at h1
  exact h1

/-- Under the induced law, almost every trajectory starts at the given state and is a legal
play. At every step, each component of its action profile has positive probability under the
corresponding player's strategy at the actual history.

Sources: Ummels and Wojtczak, *The complexity of Nash equilibria in limit-average games*,
arXiv:1109.6220v1, §2, pp. 5–6 (the product formula on cylinders); the almost-sure statement
is derived here. -/
theorem ae_play_of_inducedMeasure (G : ConcurrentGame Player State Act)
    (σ : ∀ i : Player, Strategy Player State Act G i) (s₀ : State) :
    ∀ᵐ x ∂inducedMeasure G σ s₀, trajStates x 0 = s₀ ∧
      IsPlay G (trajStates x) (fun n => (x (n + 1)).1) ∧
      ∀ n i, 0 < (σ i).prob (histOf (Preorder.frestrictLe n x)) ((x (n + 1)).1 i) := by
  filter_upwards [ae_good G σ s₀] with x hx
  refine ⟨hx.1, fun n => ⟨fun i => ?_, (hx.2 n).1.symm⟩, fun n => (hx.2 n).2⟩
  have hm := mem_actions_of_prob_pos _ ((hx.2 n).2 i)
  rwa [histOf_frestrictLe] at hm

end Support

/-! ### Payoffs -/

section Payoff

open MathlibExt.Analysis.FunctionalAnalysis.CesaroOperator (cesaroMean)
open Cslib.Automata.MeanPayoff (Mode)

variable {Player State Act : Type u}

/-- The limit-average payoff is the lower mean payoff of the reward sequence: omitting the
zero-length prefix does not affect the limit inferior.

Sources: Ummels and Wojtczak, *The complexity of Nash equilibria in limit-average games*,
arXiv:1109.6220v1, §2, p. 4 (the limit-average criterion); the reindexing is derived here. -/
theorem limitAveragePayoff_eq (G : ConcurrentGame Player State Act) (i : Player)
    (states : ℕ → State) :
    limitAveragePayoff G i states = Mode.eval .limInfAvg fun n => (G.reward i (states n) : ℝ) := by
  unfold limitAveragePayoff
  simp only [Mode.eval]
  rw [← Filter.liminf_nat_add _ 1]
  congr 1
  funext n
  simp [cesaroMean]

private theorem meanPayoffInf_bounds {ρ : ℕ → ℝ} {R : ℝ} (h : ∀ n, |ρ n| ≤ R) :
    ((-R : ℝ) : EReal) ≤ Mode.eval .limInfAvg ρ ∧ Mode.eval .limInfAvg ρ ≤ (R : EReal) := by
  have hb : ∀ n, -R ≤ cesaroMean ρ n ∧ cesaroMean ρ n ≤ R := by
    intro n
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hs : |∑ k ∈ Finset.range (n + 1), ρ k| ≤ R * ((n : ℝ) + 1) := by
      calc |∑ k ∈ Finset.range (n + 1), ρ k| ≤ ∑ k ∈ Finset.range (n + 1), |ρ k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range (n + 1), R := Finset.sum_le_sum fun k _ => h k
        _ = R * ((n : ℝ) + 1) := by simp [mul_comm]
    have := abs_le.mp hs
    unfold cesaroMean
    constructor
    · rw [le_div_iff₀ hp]; linarith
    · rw [div_le_iff₀ hp]; linarith
  have h₁ : ((-R : ℝ) : EReal) ≤ Mode.eval .limInfAvg ρ :=
    Filter.le_liminf_of_le (h := Filter.Eventually.of_forall fun n =>
      EReal.coe_le_coe_iff.mpr (hb n).1)
  have h₂ : Mode.eval .limSupAvg ρ ≤ (R : EReal) :=
    Filter.limsup_le_of_le (h := Filter.Eventually.of_forall fun n =>
      EReal.coe_le_coe_iff.mpr (hb n).2)
  exact ⟨h₁, (Cslib.Games.meanPayoffInf_le_meanPayoffSup ρ).trans h₂⟩

/-- A bound on the rewards of player `i`. -/
private noncomputable def rewardBound [Fintype State] (G : ConcurrentGame Player State Act)
    (i : Player) : ℝ :=
  ∑ s, |(G.reward i s : ℝ)|

private theorem abs_reward_le [Fintype State] (G : ConcurrentGame Player State Act) (i : Player)
    (s : State) : |(G.reward i s : ℝ)| ≤ rewardBound G i :=
  Finset.single_le_sum (f := fun s => |(G.reward i s : ℝ)|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ s)

private theorem limitAveragePayoff_bounds [Fintype State] (G : ConcurrentGame Player State Act)
    (i : Player) (states : ℕ → State) :
    ((-rewardBound G i : ℝ) : EReal) ≤ limitAveragePayoff G i states ∧
      limitAveragePayoff G i states ≤ (rewardBound G i : EReal) := by
  rw [limitAveragePayoff_eq]
  exact meanPayoffInf_bounds fun n => abs_reward_le G i _

private theorem limitAveragePayoff_ne_bot [Finite State] (G : ConcurrentGame Player State Act)
    (i : Player) (states : ℕ → State) : limitAveragePayoff G i states ≠ ⊥ := by
  have := Fintype.ofFinite State
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (limitAveragePayoff_bounds G i states).1

private theorem limitAveragePayoff_ne_top [Finite State] (G : ConcurrentGame Player State Act)
    (i : Player) (states : ℕ → State) : limitAveragePayoff G i states ≠ ⊤ := by
  have := Fintype.ofFinite State
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (limitAveragePayoff_bounds G i states).2

private theorem abs_toReal_limitAveragePayoff_le [Fintype State]
    (G : ConcurrentGame Player State Act) (i : Player) (states : ℕ → State) :
    |(limitAveragePayoff G i states).toReal| ≤ rewardBound G i := by
  have hb := limitAveragePayoff_bounds G i states
  have h1 := limitAveragePayoff_ne_bot G i states
  have h2 := limitAveragePayoff_ne_top G i states
  rw [← EReal.coe_toReal h2 h1] at hb
  exact abs_le.mpr ⟨EReal.coe_le_coe_iff.mp hb.1, EReal.coe_le_coe_iff.mp hb.2⟩

private theorem measurable_limitAveragePayoff [Finite Player] [Finite State] [Finite Act]
    (G : ConcurrentGame Player State Act) (i : Player) :
    Measurable fun x : (Π n, StepSpace Player State Act n) =>
      (limitAveragePayoff G i (trajStates x)).toReal := by
  classical
  have := Fintype.ofFinite Player
  have := Fintype.ofFinite State
  have := Fintype.ofFinite Act
  refine Measurable.ereal_toReal (Measurable.liminf fun n => ?_)
  let F : (Π j : Finset.Iic n, StepSpace Player State Act j) → ℝ := fun y =>
    if n = 0 then 0 else
      (∑ j ∈ Finset.range n,
        (if h : j ≤ n then (G.reward i (pastState y j h) : ℝ) else 0)) / (n : ℝ)
  have hF : (fun x : (Π n, StepSpace Player State Act n) =>
      ((if n = 0 then 0 else
        (∑ j ∈ Finset.range n, (G.reward i (trajStates x j) : ℝ)) / (n : ℝ) : ℝ) : EReal)) =
      (fun r : ℝ => (r : EReal)) ∘ F ∘ Preorder.frestrictLe n := by
    funext x
    simp only [Function.comp, F]
    congr 2
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := (Finset.mem_range.mp hj).le
    simp only [hjn, ↓reduceDIte, pastState_frestrictLe]
  rw [hF]
  exact measurable_coe_real_ereal.comp
    ((Measurable.of_discrete (f := F)).comp (Preorder.measurable_frestrictLe n))

end Payoff

private theorem integral_eq_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {c : ℝ} (h : ∀ᵐ x ∂μ, f x = c) :
    ∫ x, f x ∂μ = c := by
  rw [integral_congr_ae h]
  simp

private theorem integral_le_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {c : ℝ} (hf : Integrable f μ)
    (h : ∀ᵐ x ∂μ, f x ≤ c) : ∫ x, f x ∂μ ≤ c := by
  calc ∫ x, f x ∂μ ≤ ∫ _x, c ∂μ := integral_mono_ae hf (integrable_const c) h
    _ = c := by simp

/-! ### The threat profile -/

section Equilibrium

open Cslib.Automata.MeanPayoff (Mode)

variable {Player State Act : Type u} (G : ConcurrentGame Player State Act) (hTB : IsTurnBased G)

/-- A player who controls the state `s`. -/
private noncomputable def ctrl (s : State) : Player := Classical.choose (hTB s)

private theorem isControlled_ctrl (s : State) : IsControlled G s (ctrl G hTB s) :=
  Classical.choose_spec (hTB s)

variable [DecidableEq Player]

/-- The two-player zero-sum arena of player `i`: the states, with the legal joint actions as
edges, where `i` (`.even`) moves at the states it controls and the other players (`.odd`) move
at the other states. -/
@[reducible] private noncomputable def arena (i : Player) : Cslib.Games.Arena.{u, u} where
  Vertex := State
  Edge := {p : State × (Player → Act) // IsLegal G p.1 p.2}
  source e := e.1.1
  target e := G.trans e.1.1 e.1.2
  total s := ⟨⟨(s, fun j => (G.actions_nonempty j s).choose),
    fun j => (G.actions_nonempty j s).choose_spec⟩, rfl⟩
  owner s := if ctrl G hTB s = i then .even else .odd

/-- Values and positional optimal strategies of the arenas of all players. -/
private structure Data where
  val : Player → State → ℝ
  σA : ∀ i, (arena G hTB i).Strategy .even
  τA : ∀ i, (arena G hTB i).Strategy .odd
  hσ : ∀ i, Cslib.Games.Arena.IsPositional (σA i)
  hτ : ∀ i, Cslib.Games.Arena.IsPositional (τA i)
  hlow : ∀ i (π : (arena G hTB i).Play), Cslib.Games.Arena.Consistent (σA i) π →
    (val i π.start : EReal) ≤ Mode.eval .limInfAvg fun n => (G.reward i (π.edges n).1.1 : ℝ)
  hup : ∀ i (π : (arena G hTB i).Play), Cslib.Games.Arena.Consistent (τA i) π →
    Mode.eval .limSupAvg (fun n => (G.reward i (π.edges n).1.1 : ℝ)) ≤ val i π.start

private theorem nonempty_data [Finite Player] [Finite State] [Finite Act] :
    Nonempty (Data G hTB) := by
  have := Fintype.ofFinite Player
  have := Fintype.ofFinite State
  have := Fintype.ofFinite Act
  have hV : ∀ i, Finite (arena G hTB i).Vertex := fun _ => Finite.of_fintype State
  have hE : ∀ i, Finite (arena G hTB i).Edge := fun _ =>
    @Subtype.finite _ (Finite.of_fintype (State × (Player → Act))) _
  have h := fun i => @Cslib.Games.Arena.exists_positional_optimal (arena G hTB i) (hV i) (hE i)
    (fun e => (G.reward i e.1.1 : ℝ))
  choose val σA τA hσ hτ hlow hup using h
  exact ⟨⟨val, σA, τA, hσ, hτ, hlow, hup⟩⟩

variable {G hTB}

private theorem legal_of_move {i : Player} {s : State} (m : (arena G hTB i).Move s) :
    IsLegal G s m.val.1.2 := by
  have h := m.val.2
  have hs : m.val.1.1 = s := m.property
  rw [hs] at h
  exact h

private theorem owner_ctrl (s : State) :
    (arena G hTB (ctrl G hTB s)).owner
      (Cslib.Games.Arena.History.nil (arena G hTB (ctrl G hTB s)) s).last = .even := by
  change (if ctrl G hTB s = ctrl G hTB s then Cslib.Games.Player.even else .odd) = .even
  simp

/-- The move at `s` of the controller of `s` in the equilibrium play. -/
private noncomputable def mainMove (D : Data G hTB) (s : State) :
    (arena G hTB (ctrl G hTB s)).Move s :=
  D.σA (ctrl G hTB s) (Cslib.Games.Arena.History.nil _ s) (owner_ctrl s)

/-- The joint action at `s` in the equilibrium play. -/
private noncomputable def mainAct (D : Data G hTB) (s : State) : Player → Act :=
  (mainMove D s).val.1.2

private theorem mainAct_legal (D : Data G hTB) (s : State) : IsLegal G s (mainAct D s) :=
  legal_of_move _

/-- The states of the equilibrium play from `s0`. -/
private noncomputable def mainState (D : Data G hTB) (s0 : State) (n : ℕ) : State :=
  (fun s => G.trans s (mainAct D s))^[n] s0

private theorem mainState_succ (D : Data G hTB) (s0 : State) (n : ℕ) :
    mainState D s0 (n + 1) = G.trans (mainState D s0 n) (mainAct D (mainState D s0 n)) :=
  Function.iterate_succ_apply' _ _ _

private theorem owner_ne {d : Player} {s : State} (h : ¬ ctrl G hTB s = d) :
    (arena G hTB d).owner (Cslib.Games.Arena.History.nil (arena G hTB d) s).last = .odd := by
  change (if ctrl G hTB s = d then Cslib.Games.Player.even else .odd) = .odd
  simp [h]

/-- The joint action at `s` once player `d` has deviated: the punishing move of the other
players at the states that `d` does not control. -/
private noncomputable def punAct (D : Data G hTB) (d : Player) (s : State) : Player → Act :=
  if h : ctrl G hTB s = d then mainAct D s
  else (D.τA d (Cslib.Games.Arena.History.nil _ s) (owner_ne h)).val.1.2

private theorem punAct_legal (D : Data G hTB) (d : Player) (s : State) :
    IsLegal G s (punAct D d s) := by
  unfold punAct
  split_ifs with h
  · exact mainAct_legal D s
  · exact legal_of_move _

/-- A position `t` at which the history `l` leaves the equilibrium play from `s0`. -/
private def Off (D : Data G hTB) (s0 : State) (l : List (State × (Player → Act))) (t : ℕ) : Prop :=
  ∃ h : t < l.length, l[t] ≠ (mainState D s0 t, mainAct D (mainState D s0 t))

/-- The action of player `j` after the history `h` in the threat profile: the equilibrium
action, or, after the first departure from the equilibrium play, the punishing action against
the controller of the state where it happened. -/
private noncomputable def choice (D : Data G hTB) (s0 : State) (j : Player)
    (h : History Player State Act) : Act := by
  classical
  exact if hex : ∃ t, Off D s0 h.1 t then
    punAct D (ctrl G hTB (mainState D s0 (Nat.find hex))) h.2 j
  else mainAct D h.2 j

private theorem choice_mem (D : Data G hTB) (s0 : State) (j : Player)
    (h : History Player State Act) : choice D s0 j h ∈ G.actions j h.2 := by
  unfold choice
  split_ifs
  · exact punAct_legal D _ _ j
  · exact mainAct_legal D _ j

/-- The threat profile: each player plays `choice` with probability one. -/
private noncomputable def stratNE (D : Data G hTB) [Fintype Act] (s0 : State) (j : Player) :
    Strategy Player State Act G j where
  prob h a := by classical exact if a = choice D s0 j h then 1 else 0
  nonneg h a := by
    classical
    by_cases hc : a = choice D s0 j h <;> simp [hc]
  support h a ha := by
    classical
    have : a ≠ choice D s0 j h := fun hc => ha (hc ▸ choice_mem D s0 j h)
    simp [this]
  total h := by classical simp

private theorem eq_choice_of_prob_pos (D : Data G hTB) [Fintype Act] {s0 : State} {j : Player}
    {h : History Player State Act} {a : Act} (ha : 0 < (stratNE D s0 j).prob h a) :
    a = choice D s0 j h := by
  by_contra hne
  have : (stratNE D s0 j).prob h a = 0 := ite_eq_right hne
  linarith


private theorem σA_congr (D : Data G hTB) {k i : Player} (hk : k = i) (s : State)
    (o₁ : (arena G hTB k).owner (Cslib.Games.Arena.History.nil (arena G hTB k) s).last = .even)
    (o₂ : (arena G hTB i).owner (Cslib.Games.Arena.History.nil (arena G hTB i) s).last = .even) :
    ((D.σA k (Cslib.Games.Arena.History.nil _ s) o₁).val : State × (Player → Act)) =
      (D.σA i (Cslib.Games.Arena.History.nil _ s) o₂).val := by
  subst hk
  rfl

private theorem ctrl_eq_of_owner_even {i : Player} {s : State}
    (h : (arena G hTB i).owner s = .even) : ctrl G hTB s = i := by
  by_contra hc
  have : (if ctrl G hTB s = i then Cslib.Games.Player.even else .odd) = .even := h
  simp [hc] at this

private theorem ctrl_ne_of_owner_odd {i : Player} {s : State}
    (h : (arena G hTB i).owner s = .odd) : ctrl G hTB s ≠ i := by
  intro hc
  have : (if ctrl G hTB s = i then Cslib.Games.Player.even else .odd) = .odd := h
  simp [hc] at this

omit [DecidableEq Player] in
/-- Two available actions of a player with a single action are equal. -/
private theorem eq_of_single {i : Player} {s : State} {a b : Act}
    (hi : (G.actions i s).card = 1) (ha : a ∈ G.actions i s) (hb : b ∈ G.actions i s) : a = b :=
  Finset.card_le_one.mp hi.le a ha b hb

end Equilibrium

/-! ### Trajectories of the threat profile and of its deviations -/

section Analysis

open Cslib.Automata.MeanPayoff (Mode)

variable {Player State Act : Type u} [DecidableEq Player] {G : ConcurrentGame Player State Act}
  {hTB : IsTurnBased G}

private theorem off_iff (D : Data G hTB) (s0 : State) (x : Π n, StepSpace Player State Act n)
    (n t : ℕ) : Off D s0 (histOf (Preorder.frestrictLe n x)).1 t ↔
      t < n ∧ (trajStates x t, trajActs x t) ≠
        (mainState D s0 t, mainAct D (mainState D s0 t)) := by
  rw [histOf_frestrictLe]
  simp only [Off, List.length_map, List.length_finRange, List.getElem_map,
    List.getElem_finRange]
  exact ⟨fun ⟨h, hne⟩ => ⟨h, hne⟩, fun ⟨h, hne⟩ => ⟨h, hne⟩⟩

/-- Along the equilibrium play, every player plays the equilibrium action. -/
private theorem choice_of_onMain (D : Data G hTB) (s0 : State)
    {x : Π n, StepSpace Player State Act n} {n : ℕ} (j : Player)
    (hmain : ∀ t < n, trajStates x t = mainState D s0 t ∧
      trajActs x t = mainAct D (mainState D s0 t)) :
    choice D s0 j (histOf (Preorder.frestrictLe n x)) = mainAct D (trajStates x n) j := by
  have hno : ¬ ∃ t, Off D s0 (histOf (Preorder.frestrictLe n x)).1 t := by
    rintro ⟨t, ht⟩
    rw [off_iff] at ht
    obtain ⟨h1, h2⟩ := hmain t ht.1
    exact ht.2 (by rw [h1, h2])
  unfold choice
  rw [dite_eq_right hno, histOf_frestrictLe]

/-- After the first departure from the equilibrium play, at time `t0`, every player plays the
punishing action against the controller of the state at `t0`. -/
private theorem choice_of_offMain (D : Data G hTB) (s0 : State)
    {x : Π n, StepSpace Player State Act n} {n t0 : ℕ} (j : Player) (hn : t0 < n)
    (hmain : ∀ t < t0, trajStates x t = mainState D s0 t ∧
      trajActs x t = mainAct D (mainState D s0 t))
    (hdev : (trajStates x t0, trajActs x t0) ≠
      (mainState D s0 t0, mainAct D (mainState D s0 t0))) :
    choice D s0 j (histOf (Preorder.frestrictLe n x)) =
      punAct D (ctrl G hTB (mainState D s0 t0)) (trajStates x n) j := by
  classical
  have hex : ∃ t, Off D s0 (histOf (Preorder.frestrictLe n x)).1 t :=
    ⟨t0, (off_iff D s0 x n t0).mpr ⟨hn, hdev⟩⟩
  have hfind : ∀ (inst : DecidablePred fun t => Off D s0 (histOf (Preorder.frestrictLe n x)).1 t),
      @Nat.find _ inst hex = t0 := by
    intro inst
    rw [Nat.find_eq_iff]
    refine ⟨(off_iff D s0 x n t0).mpr ⟨hn, hdev⟩, fun t ht hoff => ?_⟩
    rw [off_iff] at hoff
    obtain ⟨h1, h2⟩ := hmain t ht
    exact hoff.2 (by rw [h1, h2])
  unfold choice
  rw [dite_eq_left hex, hfind, histOf_frestrictLe]

private theorem states_onMain (D : Data G hTB) {s0 : State}
    {x : Π n, StepSpace Player State Act n} (h0 : trajStates x 0 = s0)
    (htr : ∀ n, trajStates x (n + 1) = G.trans (trajStates x n) (trajActs x n)) {n : ℕ}
    (hacts : ∀ t < n, trajActs x t = mainAct D (mainState D s0 t)) :
    ∀ t ≤ n, trajStates x t = mainState D s0 t := by
  intro t ht
  induction t with
  | zero => exact h0
  | succ t ih =>
    rw [htr, ih (by omega), hacts t (by omega), mainState_succ]

/-- The payoff of a play that leaves the equilibrium play at time `t0`, by a deviation of the
controller `i` of the state there, after which the other players punish `i`, is at most the
equilibrium payoff of `i`. -/
private theorem payoff_le_of_deviation [Finite Player] [Finite State] [Finite Act]
    (D : Data G hTB) (s0 : State) (i : Player)
    {x : Π n, StepSpace Player State Act n} (t0 : ℕ)
    (htr : ∀ n, trajStates x (n + 1) = G.trans (trajStates x n) (trajActs x n))
    (hlegal : ∀ n, IsLegal G (trajStates x n) (trajActs x n))
    (hst0 : trajStates x t0 = mainState D s0 t0) (hctrl : ctrl G hTB (mainState D s0 t0) = i)
    (hpun : ∀ n, t0 < n → ctrl G hTB (trajStates x n) ≠ i →
      trajActs x n = punAct D i (trajStates x n)) :
    limitAveragePayoff G i (trajStates x) ≤ limitAveragePayoff G i (mainState D s0) := by
  have := Fintype.ofFinite Player
  have := Fintype.ofFinite State
  have := Fintype.ofFinite Act
  have hE : Finite (arena G hTB i).Edge :=
    @Subtype.finite _ (Finite.of_fintype (State × (Player → Act))) _
  -- the play after the deviation, in the arena of `i`
  let e : ℕ → (arena G hTB i).Edge := fun m =>
    ⟨(trajStates x (m + (t0 + 1)), trajActs x (m + (t0 + 1))), hlegal _⟩
  have he : ∀ m, (arena G hTB i).target (e m) = (arena G hTB i).source (e (m + 1)) := by
    intro m
    change G.trans (trajStates x (m + (t0 + 1))) (trajActs x (m + (t0 + 1))) =
      trajStates x (m + 1 + (t0 + 1))
    rw [← htr, show m + 1 + (t0 + 1) = m + (t0 + 1) + 1 by omega]
  let dev : (arena G hTB i).Play := ⟨_, ⟨e⟩, rfl, he⟩
  have hcons : Cslib.Games.Arena.Consistent (D.τA i) dev := by
    refine (Cslib.Games.Arena.consistent_iff_of_isPositional (D.hτ i) dev).mpr
      fun m owns => ?_
    have hne : ctrl G hTB (trajStates x (m + (t0 + 1))) ≠ i := ctrl_ne_of_owner_odd owns
    apply Subtype.ext
    apply Prod.ext
    · exact (D.τA i _ owns).property
    · change (D.τA i _ owns).val.1.2 = trajActs x (m + (t0 + 1))
      rw [hpun _ (by omega) hne]
      unfold punAct
      rw [dite_eq_right hne]
      rfl
  have hdev := D.hup i dev hcons
  have hdevstart : dev.start = trajStates x (t0 + 1) := by
    change trajStates x (0 + (t0 + 1)) = _
    rw [Nat.zero_add]
  rw [hdevstart] at hdev
  have hdev' : Mode.eval .limSupAvg (fun t => (G.reward i (trajStates x (t + (t0 + 1))) : ℝ)) ≤
      (D.val i (trajStates x (t0 + 1)) : EReal) := hdev
  -- the deviating edge, out of a state of `i`
  let estar : (arena G hTB i).Edge :=
    ⟨(mainState D s0 t0, trajActs x t0), by rw [← hst0]; exact hlegal t0⟩
  have hown : (arena G hTB i).owner ((arena G hTB i).source estar) = .even := by
    change (if ctrl G hTB (mainState D s0 t0) = i then Cslib.Games.Player.even else .odd) = .even
    simp [hctrl]
  have hval : D.val i ((arena G hTB i).target estar) ≤ D.val i ((arena G hTB i).source estar) :=
    Cslib.Games.Arena.value_target_le_of_owner_even (A := arena G hTB i)
      (w := fun e => (G.reward i e.1.1 : ℝ)) (val := D.val i) (σ := D.σA i) (τ := D.τA i)
      (D.hσ i) (D.hτ i) (D.hlow i) (D.hup i) hown
  have htarget : (arena G hTB i).target estar = trajStates x (t0 + 1) := by
    change G.trans (mainState D s0 t0) (trajActs x t0) = _
    rw [htr, hst0]
  -- the equilibrium play from `t0`, in the arena of `i`
  let em : ℕ → (arena G hTB i).Edge := fun m =>
    ⟨(mainState D s0 (m + t0), mainAct D (mainState D s0 (m + t0))), mainAct_legal D _⟩
  have hem : ∀ m, (arena G hTB i).target (em m) = (arena G hTB i).source (em (m + 1)) := by
    intro m
    change G.trans (mainState D s0 (m + t0)) (mainAct D (mainState D s0 (m + t0))) =
      mainState D s0 (m + 1 + t0)
    rw [show m + 1 + t0 = m + t0 + 1 by omega, mainState_succ]
  let mp : (arena G hTB i).Play := ⟨_, ⟨em⟩, rfl, hem⟩
  have hcons2 : Cslib.Games.Arena.Consistent (D.σA i) mp := by
    refine (Cslib.Games.Arena.consistent_iff_of_isPositional (D.hσ i) mp).mpr
      fun m owns => ?_
    have hc : ctrl G hTB (mainState D s0 (m + t0)) = i := ctrl_eq_of_owner_even owns
    apply Subtype.ext
    apply Prod.ext
    · exact (D.σA i _ owns).property
    · change (D.σA i _ owns).val.1.2 = (mainMove D (mainState D s0 (m + t0))).val.1.2
      unfold mainMove
      rw [σA_congr D hc _ (owner_ctrl _) owns]
      rfl
  have hmain := D.hlow i mp hcons2
  have hmpstart : mp.start = mainState D s0 t0 := by
    change mainState D s0 (0 + t0) = _
    rw [Nat.zero_add]
  rw [hmpstart] at hmain
  have hmain' : (D.val i (mainState D s0 t0) : EReal) ≤
      Mode.eval .limInfAvg (fun t => (G.reward i (mainState D s0 (t + t0)) : ℝ)) := hmain
  -- the chain of inequalities
  rw [limitAveragePayoff_eq, limitAveragePayoff_eq,
    ← Cslib.Games.meanPayoffInf_shift (fun n => (G.reward i (trajStates x n) : ℝ)) (t0 + 1),
    ← Cslib.Games.meanPayoffInf_shift (fun n => (G.reward i (mainState D s0 n) : ℝ)) t0]
  calc Mode.eval .limInfAvg (fun t => (G.reward i (trajStates x (t + (t0 + 1))) : ℝ))
      ≤ Mode.eval .limSupAvg (fun t => (G.reward i (trajStates x (t + (t0 + 1))) : ℝ)) :=
        Cslib.Games.meanPayoffInf_le_meanPayoffSup _
    _ ≤ (D.val i (trajStates x (t0 + 1)) : EReal) := hdev'
    _ ≤ (D.val i (mainState D s0 t0) : EReal) := by
        rw [← htarget]
        exact EReal.coe_le_coe_iff.mpr hval
    _ ≤ Mode.eval .limInfAvg (fun t => (G.reward i (mainState D s0 (t + t0)) : ℝ)) := hmain'

end Analysis

/-- Every turn-based concurrent limit-average game with finite nonempty sets of players and
states, a finite set of actions and decidable equality on players and states has a Nash
equilibrium from every initial state, for the induced expected payoffs.

Source: M. Ummels and D. Wojtczak, "The complexity of Nash equilibria in
limit-average games", in CONCUR 2011, LNCS 6901, pp. 482-496, Springer, 2011,
doi:10.1007/978-3-642-23217-6_32; Sections 1 to 3 of arXiv:1109.6220v1, which credit the
result to F. Thuijsman and T. E. S. Raghavan, "Perfect information stochastic games and
related classes", International Journal of Game Theory 26 (1997), 403–408. -/
theorem turnBased_hasNashEquilibrium {Player State Act : Type u}
    [Fintype Player] [Nonempty Player] [Fintype State] [Nonempty State]
    [Fintype Act] [DecidableEq Player] [DecidableEq State] :
    ∀ (G : ConcurrentGame Player State Act) (s0 : State),
      IsTurnBased G →
        ∃ σ : ∀ i : Player, Strategy Player State Act G i,
          IsNashEquilibrium G σ s0 := by
  intro G s0 hTB
  obtain ⟨D⟩ := nonempty_data G hTB
  refine ⟨stratNE D s0, fun i τ => ?_⟩
  -- under the threat profile, almost every play is the equilibrium play
  have hmainAE : ∀ᵐ x ∂inducedMeasure G (stratNE D s0) s0, trajStates x = mainState D s0 := by
    filter_upwards [ae_good G (stratNE D s0) s0] with x ⟨h0, hx⟩
    have hacts : ∀ n, trajActs x n = mainAct D (mainState D s0 n) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        have hst := states_onMain D h0 (fun k => (hx k).1) (n := n) fun t ht => ih t ht
        funext j
        rw [eq_choice_of_prob_pos D ((hx n).2 j),
          choice_of_onMain D s0 j fun t ht => ⟨hst t ht.le, ih t ht⟩, hst n le_rfl]
    funext n
    exact states_onMain D h0 (fun k => (hx k).1) (fun t _ => hacts t) n le_rfl
  have heq : expectedPayoff G (stratNE D s0) s0 i =
      (limitAveragePayoff G i (mainState D s0)).toReal := by
    unfold expectedPayoff
    exact integral_eq_of_ae_eq (hmainAE.mono fun x hx => by rw [hx])
  -- after a unilateral deviation of `i`, almost every play pays `i` at most the equilibrium payoff
  have hdevAE : ∀ᵐ x ∂inducedMeasure G (Function.update (stratNE D s0) i τ) s0,
      (limitAveragePayoff G i (trajStates x)).toReal ≤
        (limitAveragePayoff G i (mainState D s0)).toReal := by
    filter_upwards [ae_good G (Function.update (stratNE D s0) i τ) s0] with x ⟨h0, hx⟩
    have hlegal : ∀ n, IsLegal G (trajStates x n) (trajActs x n) := fun n j => by
      have := mem_actions_of_prob_pos _ ((hx n).2 j)
      rwa [histOf_frestrictLe] at this
    have hchoice : ∀ n j, j ≠ i →
        trajActs x n j = choice D s0 j (histOf (Preorder.frestrictLe n x)) := by
      intro n j hj
      have hpos := (hx n).2 j
      rw [Function.update_of_ne hj τ (stratNE D s0)] at hpos
      exact eq_choice_of_prob_pos D hpos
    suffices hle : limitAveragePayoff G i (trajStates x) ≤
        limitAveragePayoff G i (mainState D s0) from
      EReal.toReal_le_toReal hle (limitAveragePayoff_ne_bot G i _)
        (limitAveragePayoff_ne_top G i _)
    by_cases hall : ∀ n, trajActs x n = mainAct D (mainState D s0 n)
    · have : trajStates x = mainState D s0 := funext fun n =>
        states_onMain D h0 (fun k => (hx k).1) (fun t _ => hall t) n le_rfl
      rw [this]
    · push Not at hall
      classical
      set t0 := Nat.find hall with ht0def
      have ht0 : trajActs x t0 ≠ mainAct D (mainState D s0 t0) := Nat.find_spec hall
      have hbefore : ∀ t < t0, trajActs x t = mainAct D (mainState D s0 t) := fun t ht => by
        by_contra h
        exact Nat.find_min hall ht h
      have hst := states_onMain D h0 (fun k => (hx k).1) hbefore
      have hmain_before : ∀ t < t0, trajStates x t = mainState D s0 t ∧
          trajActs x t = mainAct D (mainState D s0 t) := fun t ht => ⟨hst t ht.le, hbefore t ht⟩
      have hothers : ∀ j, j ≠ i → trajActs x t0 j = mainAct D (mainState D s0 t0) j := by
        intro j hj
        rw [hchoice t0 j hj, choice_of_onMain D s0 j hmain_before, hst t0 le_rfl]
      have hctrl : ctrl G hTB (mainState D s0 t0) = i := by
        by_contra hc
        apply ht0
        funext j
        by_cases hj : j = i
        · rw [hj]
          exact eq_of_single (isControlled_ctrl G hTB (mainState D s0 t0) i (Ne.symm hc))
            (by rw [← hst t0 le_rfl]; exact hlegal t0 i) (mainAct_legal D _ i)
        · exact hothers j hj
      have hdev : (trajStates x t0, trajActs x t0) ≠
          (mainState D s0 t0, mainAct D (mainState D s0 t0)) := fun h =>
        ht0 (congrArg Prod.snd h)
      have hpun : ∀ n, t0 < n → ctrl G hTB (trajStates x n) ≠ i →
          trajActs x n = punAct D i (trajStates x n) := by
        intro n hn hc
        funext j
        by_cases hj : j = i
        · rw [hj]
          exact eq_of_single (isControlled_ctrl G hTB (trajStates x n) i (Ne.symm hc))
            (hlegal n i) (punAct_legal D i _ i)
        · rw [hchoice n j hj, choice_of_offMain D s0 j hn hmain_before hdev, hctrl]
      exact payoff_le_of_deviation D s0 i t0 (fun k => (hx k).1) hlegal (hst t0 le_rfl) hctrl
        hpun
  have hint : Integrable (fun x => (limitAveragePayoff G i (trajStates x)).toReal)
      (inducedMeasure G (Function.update (stratNE D s0) i τ) s0) :=
    Integrable.of_bound (measurable_limitAveragePayoff G i).aestronglyMeasurable
      (rewardBound G i) (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact abs_toReal_limitAveragePayoff_le G i _)
  have hdevle : expectedPayoff G (Function.update (stratNE D s0) i τ) s0 i ≤
      (limitAveragePayoff G i (mainState D s0)).toReal := by
    unfold expectedPayoff
    exact integral_le_of_ae_le hint hdevAE
  rw [heq]
  exact EReal.coe_le_coe_iff.mpr hdevle

end Cslib.ConcurrentLimitAverageWanted
