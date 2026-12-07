/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.LTL.OmegaWord
public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Basic.Countable.Basic

/-!
# ATL with strategy contexts

A strategy chooses an available move after each history. A context remembers strategies for
some agents: a new coalition strategy replaces the old choices for its members only, and
revocation removes the choices for the specified agents. The path quantification following a
strategy choice ranges over all outcomes of the resulting context, not just over one play.

See [Laroussinie and Markey, §2.1, Definitions 1–3](https://arxiv.org/abs/1307.4478v1).
We define the state and path syntax of ATL* with strategy contexts, the restricted ATL path
grammar and the memoryless quantifier, without decision or expressiveness results.
-/

@[expose] public section

namespace Cslib.Logic.ATLStrategyContexts

universe u v w x

/-- A concurrent game has a countable total Kripke model, finitely many agents, and a legal
simultaneous transition. Each agent has a nonempty set of legal moves at every state. -/
structure Game (AP : Type u) (Agent : Type v) (Move : Type w) (State : Type x) where
  /-- The underlying relation and atom valuation. -/
  model : Modal.KripkeModel State AP
  /-- States are countable. -/
  countableStates : Countable State
  /-- Every state has an outgoing edge in the underlying Kripke model. -/
  total : ∀ s, ∃ t, model.rel s t
  /-- There are finitely many agents. -/
  finiteAgents : Finite Agent
  /-- The common type of moves is nonempty. -/
  nonemptyMoves : Nonempty Move
  /-- Moves legal for an agent at a state. -/
  available : State → Agent → Set Move
  /-- Every agent can move at every state. -/
  hasMove : ∀ s a, Nonempty (available s a)
  /-- A legal joint move determines a unique next state. -/
  step : (s : State) → ((a : Agent) → available s a) → State
  /-- The state reached by a legal joint move is a Kripke successor. -/
  step_rel : ∀ s m, model.rel s (step s m)

namespace Game

variable {AP : Type u} {Agent : Type v} {Move : Type w} {State : Type x}
variable (G : Game AP Agent Move State)

/-- A game is turn based when there is an owner at each state and any two legal joint moves
agreeing on the owner's move yield the same successor. -/
def IsTurnBased : Prop :=
  ∃ owner : State → Agent, ∀ s (m n : (a : Agent) → G.available s a),
    m (owner s) = n (owner s) → G.step s m = G.step s n

/-- A finite nonempty Kripke history indexed by its last state. The initial state need not
be designated and the moves leading to the states are not part of the history. -/
inductive Track : State → Type x where
  | start (s : State) : Track s
  | extend {s t : State} : Track s → G.model.rel s t → Track t

/-- A finite history together with its last state. -/
abbrev History := Σ s, G.Track s

/-- A strategy returns a move that is legal at the end of the supplied history. -/
abbrev Strategy (a : Agent) := (h : G.History) → G.available h.1 a

/-- A strategy is memoryless if histories ending in the same state give the same move. -/
def Strategy.IsMemoryless {a : Agent} (f : G.Strategy a) : Prop :=
  ∀ h k : G.History, h.1 = k.1 → (f h).val = (f k).val

/-- A strategy for each member of a coalition. -/
abbrev CoalitionStrategy (coalition : Set Agent) := (a : coalition) → G.Strategy a.val

/-- A context specifies a strategy for some agents, leaving every other agent unconstrained. -/
abbrev Context := (a : Agent) → Option (G.Strategy a)

variable {G}

/-- No agent is bound in the empty context. -/
def Context.empty : G.Context := fun _ => none

/-- Replace exactly the strategies of the new coalition, preserving all other bindings. -/
noncomputable def Context.update (F : G.Context) {A : Set Agent}
    (f : G.CoalitionStrategy A) : G.Context := by
  classical
  exact fun a => if ha : a ∈ A then some (f ⟨a, ha⟩) else F a

/-- Remove the context bindings of exactly the agents in the coalition. -/
noncomputable def Context.revoke (F : G.Context) (A : Set Agent) : G.Context := by
  classical
  exact fun a => if a ∈ A then none else F a

/-- Each agent in the coalition receives the newly selected strategy. -/
@[simp] theorem Context.update_mem (F : G.Context) {A : Set Agent}
    (f : G.CoalitionStrategy A) {a : Agent} (ha : a ∈ A) :
    F.update f a = some (f ⟨a, ha⟩) := by
  classical
  simp [update, ha]

/-- Updating a coalition does not affect another agent's context binding. -/
@[simp] theorem Context.update_not_mem (F : G.Context) {A : Set Agent}
    (f : G.CoalitionStrategy A) {a : Agent} (ha : a ∉ A) : F.update f a = F a := by
  classical
  simp [update, ha]

/-- A revoked agent has no context binding. -/
@[simp] theorem Context.revoke_mem (F : G.Context) {A : Set Agent} {a : Agent}
    (ha : a ∈ A) : F.revoke A a = none := by
  classical
  simp [revoke, ha]

/-- Revocation preserves context bindings outside the revoked coalition. -/
@[simp] theorem Context.revoke_not_mem (F : G.Context) {A : Set Agent} {a : Agent}
    (ha : a ∉ A) : F.revoke A a = F a := by
  classical
  simp [revoke, ha]

/-- Updating a coalition and then revoking it has the same effect as just revoking it. -/
theorem Context.revoke_update (F : G.Context) {A : Set Agent} (f : G.CoalitionStrategy A) :
    (F.update f).revoke A = F.revoke A := by
  funext a
  by_cases h : a ∈ A <;> simp [h]

/-- A path suffix beginning at the last state of `h`. Its position zero is shared with `h`. -/
structure Continuation (h : G.History) where
  /-- The infinite sequence of states in the suffix. -/
  states : ωSequence State
  /-- The suffix begins at the end of `h`. -/
  starts : states 0 = h.1
  /-- Each adjacent pair follows the Kripke relation. -/
  edge : ∀ i, G.model.rel (states i) (states (i + 1))

/-- Extend the original history by the first `i` transitions of the suffix, keeping all its
original states. -/
def Continuation.trackAt {h : G.History} (ρ : G.Continuation h) : (i : ℕ) → G.Track (ρ.states i)
  | 0 => ρ.starts.symm ▸ h.2
  | i + 1 => .extend (ρ.trackAt i) (ρ.edge i)

/-- The complete history up to the given position on the continuation. -/
def Continuation.historyAt {h : G.History} (ρ : G.Continuation h) (i : ℕ) : G.History :=
  ⟨ρ.states i, ρ.trackAt i⟩

/-- The complete history at position zero is exactly the original one. -/
@[simp] theorem Continuation.historyAt_zero {h : G.History} (ρ : G.Continuation h) :
    ρ.historyAt 0 = h := by
  apply Sigma.ext ρ.starts
  exact eqRec_heq ρ.starts.symm h.2

/-- An outcome follows the context at each transition. At every position there must be a
legal joint move reaching the next state, with each bound agent following its strategy at
the complete history, including the prefix from before the current strategy choice. -/
def Continuation.IsOutcome {h : G.History} (ρ : G.Continuation h) (F : G.Context) : Prop :=
  ∀ i, ∃ m : (a : Agent) → G.available (ρ.states i) a,
    (∀ a f, F a = some f → (m a).val = (f (ρ.historyAt i)).val) ∧
      G.step (ρ.states i) m = ρ.states (i + 1)

/-- Choose the prescribed move when bound, and an arbitrary legal move otherwise. -/
noncomputable def Context.movesAt (F : G.Context) (h : G.History) :
    (a : Agent) → G.available h.1 a :=
  fun a => match F a with
  | some f => f h
  | none => Classical.choice (G.hasMove h.1 a)

/-- The histories obtained by choosing one legal continuation under the context. -/
noncomputable def Context.run (F : G.Context) (h : G.History) : ℕ → G.History
  | 0 => h
  | i + 1 =>
    let q := F.run h i
    let m := F.movesAt q
    ⟨G.step q.1 m, .extend q.2 (G.step_rel q.1 m)⟩

/-- An infinite continuation obtained by filling in the unspecified moves of the context. -/
noncomputable def Context.continuation (F : G.Context) (h : G.History) : G.Continuation h where
  states := ⟨fun i => (F.run h i).1⟩
  starts := rfl
  edge i := G.step_rel _ (F.movesAt (F.run h i))

private theorem Context.continuation_history (F : G.Context) (h : G.History) (i : ℕ) :
    (F.continuation h).historyAt i = F.run h i := by
  induction i with
  | zero => exact Continuation.historyAt_zero _
  | succ i ih =>
    have ht : (F.continuation h).trackAt i = (F.run h i).2 :=
      eq_of_heq ((Sigma.mk.inj ih).2)
    unfold Continuation.historyAt
    rw [Continuation.trackAt, ht]
    rfl

/-- Every context has a compatible outcome from every history; in particular, universal
quantification over outcomes is not vacuous in a concurrent game. -/
theorem Context.exists_outcome (F : G.Context) (h : G.History) :
    ∃ ρ : G.Continuation h, ρ.IsOutcome F := by
  refine ⟨F.continuation h, fun i => ⟨F.movesAt (F.run h i), ?_, rfl⟩⟩
  intro a f hf
  rw [F.continuation_history]
  simp [movesAt, hf]

end Game

variable {AP : Type u} {Agent : Type v} {Move : Type w} {State : Type x}

mutual

/-- State formulas can bind a coalition to strategies for a path formula, or revoke earlier
strategy bindings before evaluating another state formula. -/
inductive StateFormula (AP : Type u) (Agent : Type v) where
  | atom (p : AP)
  | not (φ : StateFormula AP Agent)
  | or (φ ψ : StateFormula AP Agent)
  | revoke (A : Set Agent) (φ : StateFormula AP Agent)
  | choose (A : Set Agent) (φ : PathFormula AP Agent)

/-- Path formulas embed state formulas and add Boolean connectives, next and strong until. -/
inductive PathFormula (AP : Type u) (Agent : Type v) where
  | state (φ : StateFormula AP Agent)
  | not (φ : PathFormula AP Agent)
  | or (φ ψ : PathFormula AP Agent)
  | next (φ : PathFormula AP Agent)
  | until (φ ψ : PathFormula AP Agent)

end

/-- Whether a strategy quantifier ranges over all history-dependent strategies or only over
memoryless ones. -/
inductive StrategyMode where
  | unrestricted
  | memoryless

/-- In the memoryless variant, every newly chosen strategy must be memoryless. In the
unrestricted variant every coalition strategy is permitted. -/
def StrategyMode.Allows (mode : StrategyMode) {G : Game AP Agent Move State}
    {A : Set Agent} (f : G.CoalitionStrategy A) : Prop :=
  match mode with
  | .unrestricted => True
  | .memoryless => ∀ a, Game.Strategy.IsMemoryless G (f a)

variable {G : Game AP Agent Move State}

mutual

/-- Evaluate a state formula at the last state of a history under a strategy context.
Coalition choice updates the context and universally checks the path formula on its outcomes. -/
def StateFormula.SatisfiesAt (mode : StrategyMode) :
    StateFormula AP Agent → G.History → G.Context → Prop
  | .atom p, h, _ => G.model.valuation h.1 p
  | .not φ, h, F => ¬ StateFormula.SatisfiesAt mode φ h F
  | .or φ ψ, h, F => StateFormula.SatisfiesAt mode φ h F ∨ StateFormula.SatisfiesAt mode ψ h F
  | .revoke A φ, h, F => StateFormula.SatisfiesAt mode φ h (F.revoke A)
  | .choose A φ, h, F =>
    ∃ f : G.CoalitionStrategy A, mode.Allows f ∧
      ∀ ρ : G.Continuation h, ρ.IsOutcome (F.update f) →
        PathFormula.SatisfiesAt mode φ ρ 0 (F.update f)

/-- Evaluate a path formula at a position of a continuation; any embedded state formula sees
the full history at that position and the current context. -/
def PathFormula.SatisfiesAt (mode : StrategyMode) :
    PathFormula AP Agent → {h : G.History} → G.Continuation h → ℕ → G.Context → Prop
  | .state φ, _, ρ, i, F => StateFormula.SatisfiesAt mode φ (ρ.historyAt i) F
  | .not φ, _, ρ, i, F => ¬ PathFormula.SatisfiesAt mode φ ρ i F
  | .or φ ψ, _, ρ, i, F =>
    PathFormula.SatisfiesAt mode φ ρ i F ∨ PathFormula.SatisfiesAt mode ψ ρ i F
  | .next φ, _, ρ, i, F => PathFormula.SatisfiesAt mode φ ρ (i + 1) F
  | .until φ ψ, _, ρ, i, F => ∃ j, PathFormula.SatisfiesAt mode ψ ρ (i + j) F ∧
      ∀ k < j, PathFormula.SatisfiesAt mode φ ρ (i + k) F

end

mutual

/-- In the restricted ATL grammar, all paths introduced by strategy choices have the shape
specified by `PathFormula.InATL`. This also checks choices inside nested state formulas. -/
def StateFormula.InATL : StateFormula AP Agent → Prop
  | .atom _ => True
  | .not φ | .revoke _ φ => StateFormula.InATL φ
  | .or φ ψ => StateFormula.InATL φ ∧ StateFormula.InATL ψ
  | .choose _ φ => PathFormula.InATL φ

/-- A restricted ATL path formula is next applied to a restricted state formula, until applied
to two restricted state formulas, or negation applied to a restricted path formula. -/
def PathFormula.InATL : PathFormula AP Agent → Prop
  | .not φ => PathFormula.InATL φ
  | .next (.state φ) => StateFormula.InATL φ
  | .until (.state φ) (.state ψ) => StateFormula.InATL φ ∧ StateFormula.InATL ψ
  | _ => False

end

mutual

/-- Relabel the named agents in a state formula, taking the image of each coalition. -/
def StateFormula.mapAgents {Player : Type v} (f : Agent ↪ Player) :
    StateFormula AP Agent → StateFormula AP Player
  | .atom p => .atom p
  | .not φ => .not (StateFormula.mapAgents f φ)
  | .or φ ψ => .or (StateFormula.mapAgents f φ) (StateFormula.mapAgents f ψ)
  | .revoke A φ => .revoke (f '' A) (StateFormula.mapAgents f φ)
  | .choose A φ => .choose (f '' A) (PathFormula.mapAgents f φ)

/-- Relabel agents throughout the state subformulas of a path formula. -/
def PathFormula.mapAgents {Player : Type v} (f : Agent ↪ Player) :
    PathFormula AP Agent → PathFormula AP Player
  | .state φ => .state (StateFormula.mapAgents f φ)
  | .not φ => .not (PathFormula.mapAgents f φ)
  | .or φ ψ => .or (PathFormula.mapAgents f φ) (PathFormula.mapAgents f ψ)
  | .next φ => .next (PathFormula.mapAgents f φ)
  | .until φ ψ => .until (PathFormula.mapAgents f φ) (PathFormula.mapAgents f ψ)

end

/-- Satisfiability is defined for a finite vocabulary of agent names. The name type embeds
into the agents of a concurrent game, and the relabelled formula holds at a singleton
history in the empty context. The game may have agents outside the image of the embedding. -/
def StateFormula.Satisfiable [Finite Agent] (mode : StrategyMode) (φ : StateFormula AP Agent) :
    Prop :=
  ∃ (Player : Type v) (Move : Type w) (State : Type x) (f : Agent ↪ Player)
    (G : Game AP Player Move State) (s : State),
    (φ.mapAgents f).SatisfiesAt mode (⟨s, .start s⟩ : G.History) Game.Context.empty

/-- Embed the path syntax of LTL using Boolean connectives, next and until. For the truth
constant the chosen atom supplies the tautology `p ∨ ¬p`. -/
def PathFormula.ofLTL (p : AP) : LTL.Formula AP → PathFormula AP Agent
  | .top => .state (.or (.atom p) (.not (.atom p)))
  | .atom q => .state (.atom q)
  | .not φ => .not (PathFormula.ofLTL p φ)
  | .and φ ψ => .not (.or (.not (PathFormula.ofLTL p φ)) (.not (PathFormula.ofLTL p ψ)))
  | .next φ => .next (PathFormula.ofLTL p φ)
  | .until φ ψ => .until (PathFormula.ofLTL p φ) (PathFormula.ofLTL p ψ)

/-- Ordinary LTL formulas embedded in the path grammar retain their truth on the same state
sequence at every position, regardless of the current strategy context. -/
theorem PathFormula.satisfiesAt_ofLTL (p : AP) (mode : StrategyMode) {h : G.History}
    (ρ : G.Continuation h) (F : G.Context) (φ : LTL.Formula AP) (i : ℕ) :
    (PathFormula.ofLTL p φ).SatisfiesAt mode ρ i F ↔
      LTL.Word.SatisfiesAt G.model.valuation ρ.states i φ := by
  classical
  induction φ generalizing i with
  | top =>
    simp only [ofLTL, SatisfiesAt, StateFormula.SatisfiesAt, LTL.Word.SatisfiesAt,
      LTL.Word.Satisfies.top_iff, iff_true]
    exact Classical.em _
  | atom q =>
    simp only [ofLTL, SatisfiesAt, StateFormula.SatisfiesAt, Game.Continuation.historyAt,
      LTL.Word.SatisfiesAt, LTL.Word.Satisfies.atom_iff, ωSequence.get_drop, Nat.add_zero]
  | not φ ih =>
    simp only [ofLTL, SatisfiesAt, ih, LTL.Word.SatisfiesAt, LTL.Word.Satisfies.not_iff]
  | and φ ψ ihφ ihψ =>
    simp only [ofLTL, SatisfiesAt, ihφ, ihψ, LTL.Word.SatisfiesAt,
      LTL.Word.Satisfies.and_iff, not_or, not_not]
  | next φ ih =>
    simp only [ofLTL, SatisfiesAt, ih]
    change _ ↔ LTL.Word.Satisfies _ (ρ.states.drop i) (.next φ)
    rw [LTL.Word.Satisfies.next_iff, LTL.Word.satisfiesAt_drop]
  | «until» φ ψ ihφ ihψ =>
    simp only [ofLTL, SatisfiesAt, ihφ, ihψ]
    change _ ↔ LTL.Word.Satisfies _ (ρ.states.drop i) (.until φ ψ)
    simp only [LTL.Word.Satisfies.until_iff, LTL.Word.satisfiesAt_drop]

end Cslib.Logic.ATLStrategyContexts
