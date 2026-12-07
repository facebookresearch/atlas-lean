/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

namespace Cslib.PartialObservationStochasticGamesWanted

open MeasureTheory
open scoped ENNReal

/-- **Concurrent games of partial observation.** A finite concurrent game with rational
transition probabilities and, for each player, an observation partition of the states. -/
structure Game where
  State : Type
  Action₁ : Type
  Action₂ : Type
  finiteState : Fintype State
  finiteAction₁ : Fintype Action₁
  finiteAction₂ : Fintype Action₂
  transition : State → Action₁ → Action₂ → PMF State
  rational : ∀ s a b t, ∃ q : ℚ≥0, transition s a b t = (q : ℝ≥0∞)
  observation₁ : Setoid State
  observation₂ : Setoid State

attribute [instance] Game.finiteState Game.finiteAction₁ Game.finiteAction₂

-- The observation block of player 1 containing a state.
def obs₁ (G : Game) (s : G.State) : Quotient G.observation₁ :=
  Quotient.mk G.observation₁ s

-- The observation block of player 2 containing a state.
def obs₂ (G : Game) (s : G.State) : Quotient G.observation₂ :=
  Quotient.mk G.observation₂ s

/-- **Complete observation for player 1.** Every observation block of player 1 is a
singleton. -/
def completeObservation₁ (G : Game) : Prop := Function.Injective (obs₁ G)

/-- **Complete observation for player 2.** Every observation block of player 2 is a
singleton. -/
def completeObservation₂ (G : Game) : Prop := Function.Injective (obs₂ G)

/-- **One-sided complete observation.** At least one player has complete observation. -/
def oneSidedCompleteObservation (G : Game) : Prop :=
  completeObservation₁ G ∨ completeObservation₂ G

/-- **Player-1 states.** Player 2's action has no effect on the transition at this
state. -/
def player₁State (G : Game) (s : G.State) : Prop :=
  ∀ a b b', G.transition s a b = G.transition s a b'

/-- **Player-2 states.** Player 1's action has no effect on the transition at this
state. -/
def player₂State (G : Game) (s : G.State) : Prop :=
  ∀ a a' b, G.transition s a b = G.transition s a' b

/-- **Turn-based games.** Every state is a player-1 state or a player-2 state. -/
def turnBased (G : Game) : Prop :=
  ∀ s, player₁State G s ∨ player₂State G s

/-- **Deterministic games.** Every transition is a Dirac distribution. -/
def deterministic (G : Game) : Prop :=
  ∀ s a b, ∃ t, G.transition s a b = PMF.pure t

/-- **Partially observable Markov decision processes.** One of the two action sets is a
singleton. -/
def pomdp (G : Game) : Prop :=
  (∃ a : G.Action₁, ∀ a', a' = a) ∨ (∃ b : G.Action₂, ∀ b', b' = b)

/-- **Plays.** An infinite play records states and both simultaneous actions, each step having
positive transition probability. -/
structure Play (G : Game) where
  states : ℕ → G.State
  actions₁ : ℕ → G.Action₁
  actions₂ : ℕ → G.Action₂
  legal : ∀ j, 0 < G.transition (states j) (actions₁ j) (actions₂ j) (states (j + 1))

/-- **Finite play prefixes.** A finite play prefix of length `n` has `n + 1` states and `n`
pairs of actions, each step having positive transition probability. -/
structure History (G : Game) (n : ℕ) where
  states : Fin (n + 1) → G.State
  actions₁ : Fin n → G.Action₁
  actions₂ : Fin n → G.Action₂
  legal : ∀ j, 0 < G.transition (states j.castSucc) (actions₁ j) (actions₂ j)
    (states j.succ)

-- Restrict an infinite play to a finite prefix.
def Play.prefix {G : Game} (r : Play G) (n : ℕ) : History G n where
  states := fun j => r.states j
  actions₁ := fun j => r.actions₁ j
  actions₂ := fun j => r.actions₂ j
  legal := fun j => r.legal j

-- Restrict a finite history to its first `m` transitions.
def History.take {G : Game} {n : ℕ} (h : History G n) (m : ℕ) (hm : m ≤ n) :
    History G m where
  states := h.states ∘ Fin.castLE (Nat.succ_le_succ hm)
  actions₁ := h.actions₁ ∘ Fin.castLE hm
  actions₂ := h.actions₂ ∘ Fin.castLE hm
  legal := fun j => h.legal (Fin.castLE hm j)

-- Player 1 sees all state observations and only its own actions in a finite prefix.
def History.observed₁ {G : Game} {n : ℕ} (h : History G n) :
    (Fin (n + 1) → Quotient G.observation₁) × (Fin n → G.Action₁) :=
  (obs₁ G ∘ h.states, h.actions₁)

-- Player 2 sees all state observations and only its own actions in a finite prefix.
def History.observed₂ {G : Game} {n : ℕ} (h : History G n) :
    (Fin (n + 1) → Quotient G.observation₂) × (Fin n → G.Action₂) :=
  (obs₂ G ∘ h.states, h.actions₂)

-- The infinite observation sequence of player 1.
def Play.observed₁ {G : Game} (r : Play G) : ℕ → Quotient G.observation₁ × G.Action₁ :=
  fun j => (obs₁ G (r.states j), r.actions₁ j)

-- The infinite observation sequence of player 2.
def Play.observed₂ {G : Game} (r : Play G) : ℕ → Quotient G.observation₂ × G.Action₂ :=
  fun j => (obs₂ G (r.states j), r.actions₂ j)

/-- **Randomized strategies.** A randomized strategy assigns an action distribution to every
finite play prefix. -/
def Strategy (G : Game) (A : Type) := ∀ n : ℕ, History G n → PMF A

/-- **Pure strategies.** A pure strategy chooses a Dirac distribution at every finite play
prefix. -/
def pureStrategy {G : Game} {A : Type} (σ : Strategy G A) : Prop :=
  ∀ n h, ∃ a, σ n h = PMF.pure a

/-- **Observation-based strategies of player 1.** Player 1's action distribution is the same
at any two finite play prefixes with the same observations of player 1 and the same actions of
player 1. -/
def observationBased₁ {G : Game} (σ : Strategy G G.Action₁) : Prop :=
  ∀ n (h k : History G n), h.observed₁ = k.observed₁ → σ n h = σ n k

/-- **Observation-based strategies of player 2.** Player 2's action distribution is the same
at any two finite play prefixes with the same observations of player 2 and the same actions of
player 2. -/
def observationBased₂ {G : Game} (π : Strategy G G.Action₂) : Prop :=
  ∀ n (h k : History G n), h.observed₂ = k.observed₂ → π n h = π n k

-- An objective is a set of infinite state sequences.
abbrev Objective (G : Game) := Set (ℕ → G.State)

-- A priority recurs infinitely often when it occurs arbitrarily late.
def recurring {G : Game} (p : G.State → ℕ) (r : ℕ → G.State) (k : ℕ) : Prop :=
  ∀ n, ∃ j, n ≤ j ∧ p (r j) = k

/-- **Parity objectives.** For a priority function `p : S → {0, …, d}`, the least priority
occurring infinitely often is even. -/
def parity {G : Game} (d : ℕ) (p : G.State → Fin (d + 1)) : Objective G :=
  {r | ∃ k, recurring (fun s => (p s).val) r k ∧ Even k ∧
    ∀ l, recurring (fun s => (p s).val) r l → k ≤ l}

-- Büchi priorities: `0` on the target set, `1` elsewhere.
noncomputable def buchiPriority {G : Game} (T : Set G.State) : G.State → Fin 2 := by
  classical
  exact fun s => if s ∈ T then 0 else 1

-- coBüchi priorities: `2` on the target set, `1` elsewhere.
noncomputable def coBuchiPriority {G : Game} (T : Set G.State) : G.State → Fin 3 := by
  classical
  exact fun s => if s ∈ T then 2 else 1

/-- **Büchi objectives.** The parity objective with priority `0` on the target set `T` and `1`
elsewhere: the play visits `T` infinitely often. -/
noncomputable def buchi {G : Game} (T : Set G.State) : Objective G :=
  parity 1 (buchiPriority T)

/-- **coBüchi objectives.** The parity objective with priority `2` on the target set `T` and
`1` elsewhere: from some point on the play stays in `T`. -/
noncomputable def coBuchi {G : Game} (T : Set G.State) : Objective G :=
  parity 2 (coBuchiPriority T)

/-- **Objectives visible to player 1.** Any two plays with the same observation sequence of
player 1 both satisfy the objective or both fail it. -/
def visible₁ {G : Game} (φ : Objective G) : Prop :=
  ∀ r t : Play G, r.observed₁ = t.observed₁ → (r.states ∈ φ ↔ t.states ∈ φ)

/-- **Objectives visible to player 2.** Any two plays with the same observation sequence of
player 2 both satisfy the objective or both fail it. -/
def visible₂ {G : Game} (φ : Objective G) : Prop :=
  ∀ r t : Play G, r.observed₂ = t.observed₂ → (r.states ∈ φ ↔ t.states ∈ φ)

-- The cylinder of plays with a prescribed finite prefix.
def cylinder {G : Game} {n : ℕ} (h : History G n) : Set (Play G) :=
  {r | r.prefix n = h}

/-- Plays carry the sigma-algebra generated by their finite-prefix cylinders. -/
instance playMeasurableSpace (G : Game) : MeasurableSpace (Play G) :=
  MeasurableSpace.generateFrom (Set.range fun h : Σ n, History G n => cylinder h.2)

-- The play event obtained by pulling a state objective back through the state projection.
def objectiveEvent {G : Game} (φ : Objective G) : Set (Play G) :=
  {r | r.states ∈ φ}

-- Finite-prefix probabilities multiply both players' independent choices and each transition.
noncomputable def historyProbability {G : Game} {n : ℕ} (s : G.State)
    (σ : Strategy G G.Action₁) (π : Strategy G G.Action₂) (h : History G n) : ℝ≥0∞ := by
  classical
  exact if h.states 0 = s then
    ∏ j : Fin n, σ j.val (h.take j.val (Nat.le_of_lt j.isLt)) (h.actions₁ j) *
      π j.val (h.take j.val (Nat.le_of_lt j.isLt)) (h.actions₂ j) *
      G.transition (h.states j.castSucc) (h.actions₁ j) (h.actions₂ j) (h.states j.succ)
    else 0

/-- **Play laws.** For each initial state and pair of randomized strategies, a probability
measure on plays whose value on the cylinder of every finite play prefix is the product of both
players' independent action probabilities and the transition probabilities along the prefix,
and `0` when the prefix does not start at the initial state. -/
structure PlayLaw (G : Game) where
  law : G.State → Strategy G G.Action₁ → Strategy G G.Action₂ → ProbabilityMeasure (Play G)
  cylinder_law : ∀ s σ π n (h : History G n),
    (law s σ π : Measure (Play G)) (cylinder h) = historyProbability s σ π h

/-- **Almost-sure winning.** Under a play law `M`, an observation-based strategy of player 1 is
almost-sure winning for an objective from a state when the objective's play event is measurable
and has probability `1` under `M` against every observation-based randomized strategy of
player 2. -/
def almostSureWinning {G : Game} (M : PlayLaw G) (s : G.State)
    (φ : Objective G) (σ : Strategy G G.Action₁) : Prop :=
  MeasurableSet (objectiveEvent φ) ∧ observationBased₁ σ ∧
    ∀ π : Strategy G G.Action₂, observationBased₂ π →
      (M.law s σ π : Measure (Play G)) (objectiveEvent φ) = 1

/-- **Positive winning.** Under a play law `M`, an observation-based strategy of player 1 is
positive winning for an objective from a state when the objective's play event is measurable and
has positive probability under `M` against every observation-based randomized strategy of
player 2. -/
def positiveWinning {G : Game} (M : PlayLaw G) (s : G.State)
    (φ : Objective G) (σ : Strategy G G.Action₁) : Prop :=
  MeasurableSet (objectiveEvent φ) ∧ observationBased₁ σ ∧
    ∀ π : Strategy G G.Action₂, observationBased₂ π →
      0 < (M.law s σ π : Measure (Play G)) (objectiveEvent φ)

/-- **Probability laws of plays.** Every finite concurrent partial-observation stochastic game
has a play law: for each initial state `s` and randomized strategies `σ` and `π` of the two
players, a probability measure on plays, with the σ-algebra generated by the cylinders of finite
play prefixes, that gives the cylinder of each finite prefix starting at `s` the product of both
players' independent action probabilities and the transition probabilities along the prefix,
and the cylinder of any other prefix probability `0`. The source defines these probabilities on
the Borel sets of plays in the product topology of the discrete finite states; the play events
of its Borel objectives are measurable for the cylinder σ-algebra used here.

Source: K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger, "Randomness for free",
*Information and Computation* 245 (2015), 3–16, doi:10.1016/j.ic.2015.06.003;
Section 2 of arXiv:1006.0673v3. Conference version: *MFCS 2010*, LNCS 6281,
246–257, doi:10.1007/978-3-642-15155-2_23. -/
public def_wanted playLaw (G : Game) :
  PlayLaw G

end Cslib.PartialObservationStochasticGamesWanted
