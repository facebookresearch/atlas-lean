/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.StrategyLogic
public import Mathlib.Data.List.Forall2

@[expose] public section

namespace Cslib.Logic.StrategyLogicImperfectInformationWanted

/-- The primitive syntax of strategy logic with observation-annotated quantifiers. -/
inductive Formula (Atom Agent Var Obs : Type) where
  | atom : Atom → Formula Atom Agent Var Obs
  | not : Formula Atom Agent Var Obs → Formula Atom Agent Var Obs
  | or : Formula Atom Agent Var Obs → Formula Atom Agent Var Obs → Formula Atom Agent Var Obs
  | next : Formula Atom Agent Var Obs → Formula Atom Agent Var Obs
  | until : Formula Atom Agent Var Obs → Formula Atom Agent Var Obs → Formula Atom Agent Var Obs
  | someStrategy : Var → Obs → Formula Atom Agent Var Obs → Formula Atom Agent Var Obs
  | bind : Agent → Var → Formula Atom Agent Var Obs → Formula Atom Agent Var Obs

namespace Formula

/-- Universal observation-annotated quantification is the dual of existential quantification. -/
def allStrategies {Atom Agent Var Obs : Type} (x : Var) (o : Obs)
    (φ : Formula Atom Agent Var Obs) : Formula Atom Agent Var Obs :=
  .not (.someStrategy x o (.not φ))

/-- Erase observations and rename atoms and agents into the prerequisite syntax. -/
def toSL {Atom Agent Var Obs Atom' Agent' : Type} (atoms : Atom → Atom')
    (agents : Agent → Agent') : Formula Atom Agent Var Obs → StrategyLogic.Formula Atom' Agent' Var
  | .atom a => .atom (atoms a)
  | .not φ => .not (toSL atoms agents φ)
  | .or φ ψ => .or (toSL atoms agents φ) (toSL atoms agents ψ)
  | .next φ => .next (toSL atoms agents φ)
  | .until φ ψ => .until (toSL atoms agents φ) (toSL atoms agents ψ)
  | .someStrategy x _ φ => .someStrategy x (toSL atoms agents φ)
  | .bind a x φ => .bind (agents a) x (toSL atoms agents φ)

def forget {Atom Agent Var Obs : Type} (φ : Formula Atom Agent Var Obs) :
    StrategyLogic.Formula Atom Agent Var := φ.toSL id id

def lifted {Atom Agent Var Obs : Type} (φ : Formula Atom Agent Var Obs) :
    StrategyLogic.Formula (Option Atom) (Option Agent) Var := φ.toSL some some

/-- The fragment whose evaluation is independent of observation-restricted quantification. -/
def QuantifierFree {Atom Agent Var Obs : Type} : Formula Atom Agent Var Obs → Prop
  | .atom _ => True
  | .not φ | .next φ | .bind _ _ φ => QuantifierFree φ
  | .or φ ψ | .until φ ψ => QuantifierFree φ ∧ QuantifierFree ψ
  | .someStrategy _ _ _ => False

end Formula

/-- A finite concurrent game with an equivalence relation for each observation symbol. -/
structure Model (Atom Agent Obs Action State : Type) where
  finiteAtoms : Finite Atom
  finiteAgents : Finite Agent
  finiteObservations : Finite Obs
  finiteActions : Finite Action
  finiteStates : Finite State
  nonemptyActions : Nonempty Action
  initial : State
  labels : State → Set Atom
  step : State → (Agent → Action) → State
  observations : Obs → Setoid State

/-- Encode possibly empty atom and agent types for the prerequisite's nonempty-type convention.
The extra atom is always false, and the extra agent has no effect on transitions. -/
def Model.game {Atom Agent Obs Action State : Type} (M : Model Atom Agent Obs Action State) :
    StrategyLogic.ConcurrentGame (Option Atom) (Option Agent) Action State := by
  letI := M.finiteAtoms
  letI := M.finiteAgents
  letI := M.finiteActions
  letI := M.finiteStates
  exact {
    finiteAtoms := inferInstance
    nonemptyAtoms := inferInstance
    finiteAgents := inferInstance
    nonemptyAgents := inferInstance
    countableActions := Finite.to_countable
    nonemptyActions := M.nonemptyActions
    countableStates := Finite.to_countable
    initial := M.initial
    labels := fun s => {a | ∃ p, a = some p ∧ p ∈ M.labels s}
    step := fun s moves => M.step s (fun a => moves (some a)) }

/-- All positions of a legal nonempty finite play, including its starting position. -/
def positions {Atom Agent Action State : Type}
    {G : StrategyLogic.ConcurrentGame Atom Agent Action State}
    {s : State} : {t : State} → G.Track s t → List State
  | _, .singleton => [s]
  | t, .snoc ρ _ => positions ρ ++ [t]

/-- Synchronous perfect recall: equal lengths and observation-equivalent positions throughout.
`List.Forall₂` enforces both requirements, including the first and last positions. -/
def Indistinguishable {Atom Agent Obs Action State : Type}
    (M : Model Atom Agent Obs Action State) (o : Obs) {s t u v : State}
    (ρ : M.game.Track s t) (ρ' : M.game.Track u v) : Prop :=
  List.Forall₂ (M.observations o).r (positions ρ) (positions ρ')

/-- Strategies on all legal finite plays, using the prerequisite's strategy at every start. -/
abbrev GlobalStrategy {Atom Agent Obs Action State : Type}
    (M : Model Atom Agent Obs Action State) := (s : State) → M.game.Strategy s

/-- Uniformity compares all observation-indistinguishable plays, including different starts. -/
def Uniform {Atom Agent Obs Action State : Type} (M : Model Atom Agent Obs Action State)
    (o : Obs) (σ : GlobalStrategy M) : Prop :=
  ∀ (s t u v : State) (ρ : M.game.Track s t) (ρ' : M.game.Track u v),
    Indistinguishable M o ρ ρ' → σ s ⟨t, ρ⟩ = σ u ⟨v, ρ'⟩

/-- Supply the irrelevant extra agent without imposing a condition on the source assignment. -/
noncomputable def normalize {Atom Agent Var Obs Action State : Type}
    (M : Model Atom Agent Obs Action State) {s : State}
    (χ : StrategyLogic.Assignment M.game s Var) :
    StrategyLogic.Assignment M.game s Var :=
  χ.set (.inl none) (fun _ => Classical.choice M.nonemptyActions)

open Classical in
/-- The semantics of strategy logic with imperfect information on `M` with strategy variables
`Var`: an evaluation relation `eval ρ χ φ`, for a track `ρ` of `M.game` from `s` to `t`, an
assignment `χ` of strategies at its last position `t` and a formula `φ`, and a model-checking
predicate on sentences, subject to the following defining equivalences. An atom holds when it
labels `t`; negation and disjunction are classical. `next φ` holds when `χ` assigns a strategy to
every agent of `M.game` (the extra agent included) and `φ` holds after one step of the outcome of
that profile, on the extended track under `χ` shifted along that step. `until φ ψ` holds when
`χ` assigns such a profile and, along its outcome, `ψ` holds after some number `i` of steps and
`φ` holds after every `j < i` steps, each time on the extended track under the shifted
assignment. `someStrategy x o φ` holds when, for some global strategy `σ` that is uniform for
`o`, `φ` holds on `ρ` once `x` is assigned `σ`'s strategy from `s` continued after `ρ`.
`bind a x φ` holds, when `a` is free in `φ` with its observations erased, exactly when `χ`
assigns a strategy to `x` and `φ` holds once `a` is assigned that strategy; when `a` is not free
there, it holds exactly when `φ` holds. On quantifier-free formulas, `χ` covering the free names
of the lifted formula (atoms and agents mapped by `some` into those of `M.game`, observations
erased) together with `eval ρ χ φ` is equivalent to strategy-logic satisfaction of the lifted
formula under `χ`. A sentence (a formula whose observation-erased form has no free names) passes
model checking exactly when, under the empty assignment completed by a constant strategy for the
extra agent, the free names of its lifted form are covered and it holds at the one-position
track at the initial position.
Assignments at the endpoint contain continuations of previously chosen strategies; the separate
track retains the full history needed when a new strategy is quantified. -/
structure Semantics {Atom Agent Obs Action State : Type}
    (M : Model Atom Agent Obs Action State) (Var : Type) where
  eval : {s t : State} → M.game.Track s t → StrategyLogic.Assignment M.game t Var →
    Formula Atom Agent Var Obs → Prop
  atom_iff : ∀ {s t} (ρ : M.game.Track s t) (χ : StrategyLogic.Assignment M.game t Var) a,
    eval ρ χ (.atom a) ↔ a ∈ M.labels t
  not_iff : ∀ {s t} (ρ : M.game.Track s t) (χ : StrategyLogic.Assignment M.game t Var) φ,
    eval ρ χ (.not φ) ↔ ¬ eval ρ χ φ
  or_iff : ∀ {s t} (ρ : M.game.Track s t) (χ : StrategyLogic.Assignment M.game t Var) φ ψ,
    eval ρ χ (.or φ ψ) ↔ eval ρ χ φ ∨ eval ρ χ ψ
  next_iff : ∀ {s t} (ρ : M.game.Track s t) (χ : StrategyLogic.Assignment M.game t Var) φ,
    eval ρ χ (.next φ) ↔ ∃ p, χ.HasProfile p ∧
      eval (ρ.append (StrategyLogic.ConcurrentGame.playPrefix p 1).2)
        (χ.shift (StrategyLogic.ConcurrentGame.playPrefix p 1).2) φ
  until_iff : ∀ {s t} (ρ : M.game.Track s t) (χ : StrategyLogic.Assignment M.game t Var) φ ψ,
    eval ρ χ (.until φ ψ) ↔ ∃ p, χ.HasProfile p ∧ ∃ i,
      eval (ρ.append (StrategyLogic.ConcurrentGame.playPrefix p i).2)
        (χ.shift (StrategyLogic.ConcurrentGame.playPrefix p i).2) ψ ∧
      ∀ j < i, eval (ρ.append (StrategyLogic.ConcurrentGame.playPrefix p j).2)
        (χ.shift (StrategyLogic.ConcurrentGame.playPrefix p j).2) φ
  someStrategy_iff : ∀ {s t} (ρ : M.game.Track s t)
    (χ : StrategyLogic.Assignment M.game t Var) x o φ,
    eval ρ χ (.someStrategy x o φ) ↔ ∃ σ : GlobalStrategy M, Uniform M o σ ∧
      eval ρ (χ.set (.inr x) ((σ s).shift ρ)) φ
  bind_iff : ∀ {s t} (ρ : M.game.Track s t) (χ : StrategyLogic.Assignment M.game t Var) a x φ,
    eval ρ χ (.bind a x φ) ↔
      if Sum.inl a ∈ φ.forget.free then
        ∃ f, χ (.inr x) = some f ∧ eval ρ (χ.set (.inl (some a)) f) φ
      else eval ρ χ φ
  agrees_with_strategy_logic : ∀ {s t} (ρ : M.game.Track s t)
    (χ : StrategyLogic.Assignment M.game t Var) (φ : Formula Atom Agent Var Obs),
    φ.QuantifierFree →
      (χ.Covers φ.lifted.free ∧ eval ρ χ φ ↔ φ.lifted.Satisfies χ)
  modelCheck : {φ : Formula Atom Agent Var Obs // φ.forget.IsSentence} → Prop
  modelCheck_iff : ∀ Φ,
    modelCheck Φ ↔
      let χ := normalize M
        (StrategyLogic.Assignment.empty : StrategyLogic.Assignment M.game M.initial Var)
      χ.Covers Φ.val.lifted.free ∧ eval (.singleton : M.game.Track M.initial M.initial) χ Φ.val

/-- Satisfaction requires an assignment of the free names, as in strategy logic. -/
noncomputable def Semantics.Satisfies {Atom Agent Var Obs Action State : Type}
    {M : Model Atom Agent Obs Action State} (S : Semantics M Var) {s t : State}
    (ρ : M.game.Track s t) (χ : StrategyLogic.Assignment M.game t Var)
    (φ : Formula Atom Agent Var Obs) : Prop :=
  (normalize M χ).Covers φ.lifted.free ∧ S.eval ρ (normalize M χ) φ

/-- A sentence is true in a model at its one-position initial history. -/
noncomputable def Semantics.TrueIn {Atom Agent Var Obs Action State : Type}
    {M : Model Atom Agent Obs Action State} (S : Semantics M Var)
    (φ : Formula Atom Agent Var Obs) : Prop :=
  φ.forget.IsSentence ∧ S.Satisfies (.singleton : M.game.Track M.initial M.initial)
    (StrategyLogic.Assignment.empty : StrategyLogic.Assignment M.game M.initial Var) φ

/-- Strategy logic with imperfect information: observation-annotated syntax, finite games,
synchronous perfect recall, uniform strategy quantification, bindings and temporal evaluation
on assigned outcomes, and sentence model checking at the initial singleton history. The types
of atoms, agents, variables and observations are part of the input. Only actions and positions
are required to be nonempty; `Model.game` encodes the prerequisite's additional nonemptiness
conventions without restricting the source symbol sets. The model-checking component is a
truth predicate with its defining equivalence, with no decidability assertion.
Source: R. Berthon, B. Maubert, A. Murano, S. Rubin and M. Y. Vardi, "Strategy logic with
imperfect information", LICS 2017, pp. 1–12, doi:10.1109/LICS.2017.8005136;
extended version https://arxiv.org/abs/1805.12592v2, Section II. -/
public def_wanted strategy_logic_with_imperfect_information
    (Atom Agent Var Obs Action State : Type) [Finite Var]
    (M : Model Atom Agent Obs Action State) : Semantics M Var

end Cslib.Logic.StrategyLogicImperfectInformationWanted
