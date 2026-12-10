/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Timed.TimedAutomaton
public import Mathlib.Data.Fintype.Option
public import Mathlib.Order.Interval.Set.Defs

@[expose] public section

set_option autoImplicit false

namespace Cslib.Timed.ExecutionTimeOpacity

/-- Conjunctions of the five permitted integer comparisons, including the empty conjunction. -/
inductive IsConjunctive {Clock : Type*} : ClockConstraint Clock → Prop
  | tt : IsConjunctive .tt
  | lt (x : Clock) (d : Int) : IsConjunctive (.lt x d)
  | le (x : Clock) (d : Int) : IsConjunctive (.le x d)
  | eq (x : Clock) (d : Int) : IsConjunctive (.eq x d)
  | ge (x : Clock) (d : Int) : IsConjunctive (.ge x d)
  | gt (x : Clock) (d : Int) : IsConjunctive (.gt x d)
  | and {g h : ClockConstraint Clock} :
      IsConjunctive g → IsConjunctive h → IsConjunctive (.and g h)

/-- A finite timed automaton with a private location and a partition of visible actions.
`none` represents the silent label. Final-location urgency is imposed by `Path`. -/
structure Automaton where
  Loc : Type
  Act : Type
  Clock : Type
  [finiteLoc : Finite Loc]
  [finiteAct : Finite Act]
  [finiteClock : Finite Clock]
  [decidableClock : DecidableEq Clock]
  base : TimedAutomaton Loc (Option Act) Clock
  initialLocation : Loc
  initial_eq : base.initial = {initialLocation}
  privateLocation : Loc
  finalLocations : Set Loc
  private_not_final : privateLocation ∉ finalLocations
  finite_edges : Set.Finite
    {e : Loc × Option Act × ClockConstraint Clock × Set Clock × Loc |
      base.Trans e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2}
  invariant_conjunctive : ∀ q, IsConjunctive (base.invariant q)
  guard_conjunctive : ∀ q a g R q', base.Trans q a g R q' → IsConjunctive g
  final_no_edges : ∀ q ∈ finalLocations, ∀ a g R q', ¬base.Trans q a g R q'
  controllable : Set Act

attribute [instance] Automaton.finiteLoc Automaton.finiteAct Automaton.finiteClock
  Automaton.decidableClock

/-- The uncontrollable part of the action partition is the complement of `controllable`. -/
def uncontrollable (A : Automaton) : Set A.Act := A.controllableᶜ

abbrev Config (A : Automaton) := TimedAutomaton.Config A.Loc A.Clock

abbrev Segment (A : Automaton) := NNReal × Option A.Act × Config A

/-- A finite alternating sequence of delays and edges, with urgent final locations. -/
def Path (A : Automaton) (c : Config A) : List (Segment A) → Prop
  | [] => A.base.Valid c
  | (d, a, c') :: rest =>
      ∃ middle, A.base.Delay d c middle ∧
        (c.1 ∈ A.finalLocations → d = 0) ∧
        A.base.Step a middle c' ∧ Path A c' rest

def endState (A : Automaton) (c : Config A) : List (Segment A) → Config A
  | [] => c
  | (_, _, c') :: rest => endState A c' rest

/-- An accepting run starts at the unique initial location with every clock zero. -/
structure Run (A : Automaton) where
  steps : List (Segment A)
  starts : A.base.IsInitial (A.initialLocation, ClockValuation.zero A.Clock)
  path : Path A (A.initialLocation, ClockValuation.zero A.Clock) steps
  finishes : (endState A (A.initialLocation, ClockValuation.zero A.Clock) steps).1 ∈
    A.finalLocations

def duration (A : Automaton) (r : Run A) : NNReal := (r.steps.map Prod.fst).sum

/-- Delays preserve locations, so the initial and post-edge locations determine all visits. -/
def IsPrivate (A : Automaton) (r : Run A) : Prop :=
  A.initialLocation = A.privateLocation ∨
    ∃ step ∈ r.steps, step.2.2.1 = A.privateLocation

def privateDurations (A : Automaton) (allowed : Run A → Prop) : Set NNReal :=
  {d | ∃ r : Run A, allowed r ∧ IsPrivate A r ∧ duration A r = d}

def publicDurations (A : Automaton) (allowed : Run A → Prop) : Set NNReal :=
  {d | ∃ r : Run A, allowed r ∧ ¬IsPrivate A r ∧ duration A r = d}

def FullyOpaque (A : Automaton) : Prop :=
  privateDurations A (fun _ => True) = publicDurations A (fun _ => True)

/-- Strategies choose subsets of controllable actions at absolute nonnegative times. -/
abbrev Strategy (A : Automaton) := NNReal → Set {a : A.Act // a ∈ A.controllable}

/-- Visible actions are enabled when uncontrollable or selected by the strategy.
Silent edges are uncontrollable and always allowed, following their use in the source's
controlled semantics; their guards and invariants remain enforced by `Path`. -/
def Enabled (A : Automaton) (σ : Strategy A) (t : NNReal) : Option A.Act → Prop
  | none => True
  | some a => a ∈ uncontrollable A ∨ ∃ h : a ∈ A.controllable, ⟨a, h⟩ ∈ σ t

def CompatibleFrom (A : Automaton) (σ : Strategy A) (t : NNReal) :
    List (Segment A) → Prop
  | [] => True
  | (d, a, _) :: rest => Enabled A σ (t + d) a ∧ CompatibleFrom A σ (t + d) rest

def Compatible (A : Automaton) (σ : Strategy A) (r : Run A) : Prop :=
  CompatibleFrom A σ 0 r.steps

def FullyOpaqueWith (A : Automaton) (σ : Strategy A) : Prop :=
  privateDurations A (Compatible A σ) = publicDurations A (Compatible A σ)

/-- Each closed bounded time interval has a finite partition into nonempty intervals
on which the strategy is constant. Order-connected sets allow open or closed endpoints
and singleton pieces, without identifying the values on opposite sides of a change. -/
def FinitelyVarying (A : Automaton) (σ : Strategy A) : Prop :=
  ∀ s e : NNReal, s ≤ e → ∃ n : Nat, ∃ pieces : Fin n → Set NNReal,
    (∀ t, t ∈ Set.Icc s e ↔ ∃ i, t ∈ pieces i) ∧
    (∀ i, (pieces i).Nonempty ∧ (pieces i).OrdConnected ∧
      ∀ t ∈ pieces i, ∀ u ∈ pieces i, σ t = σ u) ∧
    (∀ i j, i ≠ j → Disjoint (pieces i) (pieces j))

/-- The strategy emptiness problem assigns to a timed automaton the proposition that
its set of fully execution-time-opacity-enforcing strategies is empty. The refinement
specifies that proposition exactly; no decision algorithm is asserted. The quantifier
ranges over all strategies, with finite variation retained as a separate property.

Source: Étienne André, Marie Duflot, Laetitia Laversa and Engel Lefaucheux,
"Execution-time opacity control for timed automata", Software and Systems Modeling
(2026), doi:10.1007/s10270-026-01395-5, Definitions 1–2 and 5–8, Assumption 1,
and the strategy emptiness problem in Section 3. Silent edges are uncontrollable and
always allowed, following their use in the source's controlled semantics. -/
def_wanted strategyEmptiness (A : Automaton) :
  {P : Prop // P ↔ {σ : Strategy A | FullyOpaqueWith A σ} = ∅}

end Cslib.Timed.ExecutionTimeOpacity
