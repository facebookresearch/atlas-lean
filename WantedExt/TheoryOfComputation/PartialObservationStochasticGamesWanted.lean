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

/-- A finite concurrent game with rational transitions and an observation partition per player. -/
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

/-- The observation block containing a state. -/
def obs₁ (G : Game) (s : G.State) : Quotient G.observation₁ :=
  Quotient.mk G.observation₁ s

/-- The observation block containing a state for player 2. -/
def obs₂ (G : Game) (s : G.State) : Quotient G.observation₂ :=
  Quotient.mk G.observation₂ s

/-- Complete observation means that every observation block is a singleton. -/
def completeObservation₁ (G : Game) : Prop := Function.Injective (obs₁ G)

/-- Complete observation for player 2. -/
def completeObservation₂ (G : Game) : Prop := Function.Injective (obs₂ G)

/-- At least one player has complete observation. -/
def oneSidedCompleteObservation (G : Game) : Prop :=
  completeObservation₁ G ∨ completeObservation₂ G

/-- Player 2's action has no effect on the transition at this state. -/
def player₁State (G : Game) (s : G.State) : Prop :=
  ∀ a b b', G.transition s a b = G.transition s a b'

/-- Player 1's action has no effect on the transition at this state. -/
def player₂State (G : Game) (s : G.State) : Prop :=
  ∀ a a' b, G.transition s a b = G.transition s a' b

/-- Every state belongs to at least one of the two turn-based state classes. -/
def turnBased (G : Game) : Prop :=
  ∀ s, player₁State G s ∨ player₂State G s

/-- Every transition is a Dirac distribution. -/
def deterministic (G : Game) : Prop :=
  ∀ s a b, ∃ t, G.transition s a b = PMF.pure t

/-- A partially observable Markov decision process has a singleton action set. -/
def pomdp (G : Game) : Prop :=
  (∃ a : G.Action₁, ∀ a', a' = a) ∨ (∃ b : G.Action₂, ∀ b', b' = b)

/-- An infinite play records states and both simultaneous actions, with positive transitions. -/
structure Play (G : Game) where
  states : ℕ → G.State
  actions₁ : ℕ → G.Action₁
  actions₂ : ℕ → G.Action₂
  legal : ∀ j, 0 < G.transition (states j) (actions₁ j) (actions₂ j) (states (j + 1))

/-- A finite play prefix of length `n` has `n + 1` states and `n` pairs of actions. -/
structure History (G : Game) (n : ℕ) where
  states : Fin (n + 1) → G.State
  actions₁ : Fin n → G.Action₁
  actions₂ : Fin n → G.Action₂
  legal : ∀ j, 0 < G.transition (states j.castSucc) (actions₁ j) (actions₂ j)
    (states j.succ)

/-- Restrict an infinite play to a finite prefix. -/
def Play.prefix {G : Game} (r : Play G) (n : ℕ) : History G n where
  states := fun j => r.states j
  actions₁ := fun j => r.actions₁ j
  actions₂ := fun j => r.actions₂ j
  legal := fun j => r.legal j

/-- Restrict a finite history to its first `m` transitions. -/
def History.take {G : Game} {n : ℕ} (h : History G n) (m : ℕ) (hm : m ≤ n) :
    History G m where
  states := h.states ∘ Fin.castLE (Nat.succ_le_succ hm)
  actions₁ := h.actions₁ ∘ Fin.castLE hm
  actions₂ := h.actions₂ ∘ Fin.castLE hm
  legal := fun j => h.legal (Fin.castLE hm j)

/-- Player 1 sees all state observations and only its own actions in a finite prefix. -/
def History.observed₁ {G : Game} {n : ℕ} (h : History G n) :
    (Fin (n + 1) → Quotient G.observation₁) × (Fin n → G.Action₁) :=
  (obs₁ G ∘ h.states, h.actions₁)

/-- Player 2 sees all state observations and only its own actions in a finite prefix. -/
def History.observed₂ {G : Game} {n : ℕ} (h : History G n) :
    (Fin (n + 1) → Quotient G.observation₂) × (Fin n → G.Action₂) :=
  (obs₂ G ∘ h.states, h.actions₂)

/-- The infinite observation sequence of player 1. -/
def Play.observed₁ {G : Game} (r : Play G) : ℕ → Quotient G.observation₁ × G.Action₁ :=
  fun j => (obs₁ G (r.states j), r.actions₁ j)

/-- The infinite observation sequence of player 2. -/
def Play.observed₂ {G : Game} (r : Play G) : ℕ → Quotient G.observation₂ × G.Action₂ :=
  fun j => (obs₂ G (r.states j), r.actions₂ j)

/-- A randomized strategy assigns an action distribution to every finite play prefix. -/
def Strategy (G : Game) (A : Type) := ∀ n : ℕ, History G n → PMF A

/-- A pure strategy chooses a Dirac distribution at every history. -/
def pureStrategy {G : Game} {A : Type} (σ : Strategy G A) : Prop :=
  ∀ n h, ∃ a, σ n h = PMF.pure a

/-- Player 1's action distribution depends only on its observation history. -/
def observationBased₁ {G : Game} (σ : Strategy G G.Action₁) : Prop :=
  ∀ n (h k : History G n), h.observed₁ = k.observed₁ → σ n h = σ n k

/-- Player 2's action distribution depends only on its observation history. -/
def observationBased₂ {G : Game} (π : Strategy G G.Action₂) : Prop :=
  ∀ n (h k : History G n), h.observed₂ = k.observed₂ → π n h = π n k

/-- An objective is a set of infinite state sequences. -/
abbrev Objective (G : Game) := Set (ℕ → G.State)

/-- A priority recurs infinitely often when it occurs arbitrarily late. -/
def recurring {G : Game} (p : G.State → ℕ) (r : ℕ → G.State) (k : ℕ) : Prop :=
  ∀ n, ∃ j, n ≤ j ∧ p (r j) = k

/-- Min-parity: the least priority occurring infinitely often is even. -/
def parity {G : Game} (d : ℕ) (p : G.State → Fin (d + 1)) : Objective G :=
  {r | ∃ k, recurring (fun s => (p s).val) r k ∧ Even k ∧
    ∀ l, recurring (fun s => (p s).val) r l → k ≤ l}

/-- The Büchi objective visits the target set infinitely often. -/
def buchi {G : Game} (T : Set G.State) : Objective G :=
  {r | ∀ n, ∃ j, n ≤ j ∧ r j ∈ T}

/-- The coBüchi objective eventually stays in the target set. -/
def coBuchi {G : Game} (T : Set G.State) : Objective G :=
  {r | ∃ n, ∀ j, n ≤ j → r j ∈ T}

/-- Büchi assigns priority 0 to targets and priority 1 to other states. -/
noncomputable def buchiPriority {G : Game} (T : Set G.State) : G.State → Fin 2 := by
  classical
  exact fun s => if s ∈ T then 0 else 1

/-- coBüchi assigns priority 2 to targets and priority 1 to other states. -/
noncomputable def coBuchiPriority {G : Game} (T : Set G.State) : G.State → Fin 3 := by
  classical
  exact fun s => if s ∈ T then 2 else 1

/-- Visibility means that equal observation sequences determine equal objective satisfaction. -/
def visible₁ {G : Game} (φ : Objective G) : Prop :=
  ∀ r t : Play G, r.observed₁ = t.observed₁ → (r.states ∈ φ ↔ t.states ∈ φ)

/-- Visibility for player 2. -/
def visible₂ {G : Game} (φ : Objective G) : Prop :=
  ∀ r t : Play G, r.observed₂ = t.observed₂ → (r.states ∈ φ ↔ t.states ∈ φ)

/-- The cylinder consisting of plays with a prescribed finite prefix. -/
def cylinder {G : Game} {n : ℕ} (h : History G n) : Set (Play G) :=
  {r | r.prefix n = h}

/-- Plays carry the sigma-algebra generated by their finite-prefix cylinders. -/
instance playMeasurableSpace (G : Game) : MeasurableSpace (Play G) :=
  MeasurableSpace.generateFrom (Set.range fun h : Σ n, History G n => cylinder h.2)

/-- The play event obtained by pulling a state objective back through the state projection. -/
def objectiveEvent {G : Game} (φ : Objective G) : Set (Play G) :=
  {r | r.states ∈ φ}

/-- Finite-prefix probabilities multiply both players' independent choices and each transition. -/
noncomputable def historyProbability {G : Game} {n : ℕ} (s : G.State)
    (σ : Strategy G G.Action₁) (π : Strategy G G.Action₂) (h : History G n) : ℝ≥0∞ := by
  classical
  exact if h.states 0 = s then
    ∏ j : Fin n, σ j.val (h.take j.val (Nat.le_of_lt j.isLt)) (h.actions₁ j) *
      π j.val (h.take j.val (Nat.le_of_lt j.isLt)) (h.actions₂ j) *
      G.transition (h.states j.castSucc) (h.actions₁ j) (h.actions₂ j) (h.states j.succ)
    else 0

/-- The induced probability laws and the Büchi/coBüchi specializations of min-parity. -/
structure QualitativeWinningModel (G : Game) where
  law : G.State → Strategy G G.Action₁ → Strategy G G.Action₂ → ProbabilityMeasure (Play G)
  cylinder_law : ∀ s σ π n (h : History G n),
    (law s σ π : Measure (Play G)) (cylinder h) = historyProbability s σ π h
  buchi_eq_parity : ∀ T : Set G.State, buchi T = parity 1 (buchiPriority T)
  coBuchi_eq_parity : ∀ T : Set G.State, coBuchi T = parity 2 (coBuchiPriority T)

/-- Almost-sure winning requires a measurable objective event and probability 1 against every
observation-based randomized opponent. -/
def almostSureWinning {G : Game} (M : QualitativeWinningModel G) (s : G.State)
    (φ : Objective G) (σ : Strategy G G.Action₁) : Prop :=
  MeasurableSet (objectiveEvent φ) ∧ observationBased₁ σ ∧
    ∀ π : Strategy G G.Action₂, observationBased₂ π →
      (M.law s σ π : Measure (Play G)) (objectiveEvent φ) = 1

/-- Positive winning requires a measurable objective event and positive probability separately
against every observation-based randomized opponent. -/
def positiveWinning {G : Game} (M : QualitativeWinningModel G) (s : G.State)
    (φ : Objective G) (σ : Strategy G G.Action₁) : Prop :=
  MeasurableSet (objectiveEvent φ) ∧ observationBased₁ σ ∧
    ∀ π : Strategy G G.Action₂, observationBased₂ π →
      0 < (M.law s σ π : Measure (Play G)) (objectiveEvent φ)

/-- Finite concurrent partial-observation stochastic games have rational normalized transitions
and observation partitions. Their strategies use finite observation histories and may be pure
or randomized. The induced play probability is determined by the initial state, the two
strategies, and the transition probabilities through the cylinder formula. Objectives are sets
of infinite state sequences, and their play events are pullbacks through `Play.states`.
The source defines probabilities for Borel objectives in the product topology of discrete
finite states. Here `almostSureWinning` and `positiveWinning` explicitly require the pullback
`objectiveEvent φ` to be measurable in the cylinder-generated play sigma-algebra; this guards
the event used by the probability law directly. This includes the source's Borel objectives,
whose state-projection pullbacks are measurable, without asserting that every state objective
with a measurable pullback is Borel on all state sequences.
The min-parity objective has Büchi priorities {0,1} and coBüchi priorities {1,2}; visibility
compares state-objective satisfaction under equal observation sequences. Almost-sure and
positive winning require respectively probability 1 and positive probability against every
observation-based randomized opponent. The complete-observation, one-sided, turn-based,
deterministic, and POMDP special cases are defined above.

Source: K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger, "Randomness for free",
*Information and Computation* 245 (2015), 3–16, doi:10.1016/j.ic.2015.06.003;
Section 2 of arXiv:1006.0673v3. Conference version: *MFCS 2010*, LNCS 6281,
246–257, doi:10.1007/978-3-642-15155-2_23. -/
public def_wanted partial_observation_stochastic_games_wanted (G : Game) :
  QualitativeWinningModel G

end Cslib.PartialObservationStochasticGamesWanted
