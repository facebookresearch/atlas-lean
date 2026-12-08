/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Concurrent limit-average games and their Nash equilibria
-/
module

public import Batteries.Util.ProofWanted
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

@[expose] public section

set_option autoImplicit false

namespace Cslib.ConcurrentLimitAverageWanted

universe u

open MeasureTheory ProbabilityTheory

open scoped ENNReal MeasureTheory

/-!
# Concurrent limit-average games and their Nash equilibria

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
transition, and zero otherwise. Players randomize independently. -/
noncomputable def stepWeight {Player State Act : Type u} [Fintype Player]
    [Fintype State] [Fintype Act] [DecidableEq Player] [DecidableEq State]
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

/-- Each one-step kernel is Markov: the cylinder weights sum to one. -/
noncomputable instance instMarkovStep {Player State Act : Type u}
    [Fintype Player] [Nonempty Player] [Fintype State] [Nonempty State]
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
initial state, by the Ionescu-Tulcea theorem. -/
noncomputable def inducedMeasure {Player State Act : Type u}
    [Fintype Player] [Nonempty Player] [Fintype State] [Nonempty State]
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

/-- Every turn-based concurrent limit-average game with finite nonempty sets of players and
states, a finite set of actions and decidable equality on players and states has a Nash
equilibrium from every initial state, for the induced expected payoffs.

Source: M. Ummels and D. Wojtczak, "The complexity of Nash equilibria in
limit-average games", in CONCUR 2011, LNCS 6901, pp. 482-496, Springer, 2011,
doi:10.1007/978-3-642-23217-6_32; Sections 1 to 3 of arXiv:1109.6220v1, which credit the
result to F. Thuijsman and T. E. S. Raghavan, "Perfect information stochastic games and
related classes", International Journal of Game Theory 26 (1997), 403–408. -/
public theorem_wanted turnBased_hasNashEquilibrium {Player State Act : Type u}
    [Fintype Player] [Nonempty Player] [Fintype State] [Nonempty State]
    [Fintype Act] [DecidableEq Player] [DecidableEq State] :
    ∀ (G : ConcurrentGame Player State Act) (s0 : State),
      IsTurnBased G →
        ∃ σ : ∀ i : Player, Strategy Player State Act G i,
          IsNashEquilibrium G σ s0

end Cslib.ConcurrentLimitAverageWanted
