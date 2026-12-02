/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.Sequential

/-!
# Human-in-the-loop controllers

This formalizes the model of W. Li, D. Sadigh, S. S. Sastry, and S. A. Seshia,
*Synthesis for Human-in-the-Loop Control Systems*, TACAS 2014, §§3.1–3.2.
<https://sites.bu.edu/depend/files/2017/02/hilp-tacas14.pdf>

The input and output variable families have separate tags, even if they use the same index
type: in `X ⊕ (Y ⊕ Unit)` they occupy distinct summands, and the last summand is the fresh
`auto` coordinate. A Boolean valuation represents the subset on which it is `true`. Thus the
input and output alphabets represent the powersets of the respective finite families, and an
advisory-augmented valuation is an input valuation paired with a Boolean.

At time `n` the advisory machine reads the current environmental input and sends its result
`auto` to the automatic controller and the human in that same step. `auto = false` requests a
takeover; only the independent `active` signal selects the human output. The automatic and
advisory machines advance in either case. The failure label describes the automatic state
before the step and does not rule out any trace.

`Controller.Realizes` composes the two machines with an arbitrary human stream relation.
A temporal specification can be a predicate on the environmental input and selected output
streams. `Controller.withMealyHuman` gives a Mealy realization for the deterministic case.
-/

@[expose] public section

namespace Cslib.ControlTheory.HumanInTheLoop

open Cslib.Automata

/-- A valuation of the environmental input variables indexed by `X`. -/
structure InputValuation (X : Type*) where
  /-- The Boolean value of an input variable. -/
  value : X → Bool

/-- A valuation of the output variables indexed by `Y`. -/
structure OutputValuation (Y : Type*) where
  /-- The Boolean value of an output variable. -/
  value : Y → Bool

/-- The common input letter of the automatic controller and the human. -/
structure AdvisedInput (X : Type*) where
  /-- The current environmental input. -/
  input : InputValuation X
  /-- The current advisory; `false` requests a takeover. -/
  auto : Bool

/-- A relation between complete streams of advised inputs and human outputs. It may relate
an input to many outputs or to none, and may constrain outputs using input and output history.
No causality, determinism, or compliance condition is imposed by this type. -/
abbrev HumanBehavior (X Y : Type*) :=
  (ℕ → AdvisedInput X) → (ℕ → OutputValuation Y) → Prop

/-- The machine part of a human-in-the-loop controller, with finite variable families and finite
state types. The human behavior is supplied separately in `Controller.Realizes`. -/
structure Controller (X Y ACState VCState : Type*)
    [Finite X] [Finite Y] [Finite ACState] [Finite VCState] where
  /-- The automatic controller reads the environment and the advisory. -/
  automatic : MealyMachine ACState (AdvisedInput X) (OutputValuation Y)
  /-- The advisory controller reads the environment and emits `auto`. -/
  advisory : MealyMachine VCState (InputValuation X) Bool
  /-- The states of the automatic controller that are failure-prone have label `true`. -/
  failure : ACState → Bool

/-- The two successor states and the signals produced by the machine part in one step. -/
structure StepResult (X Y ACState VCState : Type*) where
  /-- The successor automatic and advisory states, in that order. -/
  nextState : ACState × VCState
  /-- The advised input read by both the automatic controller and the human in this step. -/
  humanInput : AdvisedInput X
  /-- The automatic controller's output, before selection by `active`. -/
  automaticOutput : OutputValuation Y

variable {X Y ACState VCState HumanState : Type*}

/-- The behavior of a human modeled by a Mealy machine: a stream of states starts at the
machine's start state and each step from its current state yields the next state and current
human output. -/
def mealyHuman (hc : MealyMachine HumanState (AdvisedInput X) (OutputValuation Y)) :
    HumanBehavior X Y :=
  fun inputs outputs => ∃ states : ℕ → HumanState, states 0 = hc.start ∧
    ∀ n, hc.step (states n) (inputs n) = (states (n + 1), outputs n)

namespace Controller

variable [Finite X] [Finite Y] [Finite ACState] [Finite VCState]

/-- The initial automatic and advisory states, in that order. -/
def start (c : Controller X Y ACState VCState) : ACState × VCState :=
  (c.automatic.start, c.advisory.start)

/-- Advance both machines on the current input. The advisory result from the current advisory
state and input is passed unchanged to the automatic machine and made available to the human. -/
def step (c : Controller X Y ACState VCState) (q : ACState × VCState) (input : InputValuation X) :
    StepResult X Y ACState VCState :=
  let vc := c.advisory.step q.2 input
  let advised : AdvisedInput X := ⟨input, vc.2⟩
  let ac := c.automatic.step q.1 advised
  ⟨(ac.1, vc.1), advised, ac.2⟩

/-- The pair of machine states before reading `inputs n`, after exactly `n` steps. -/
def stateAt (c : Controller X Y ACState VCState) (inputs : ℕ → InputValuation X) :
    ℕ → ACState × VCState
  | 0 => c.start
  | n + 1 => (c.step (c.stateAt inputs n) (inputs n)).nextState

/-- The signals and successor states from reading `inputs n` in the state at time `n`. -/
def stepAt (c : Controller X Y ACState VCState) (inputs : ℕ → InputValuation X) (n : ℕ) :
    StepResult X Y ACState VCState :=
  c.step (c.stateAt inputs n) (inputs n)

/-- The failure label of the automatic state before the step at time `n`. -/
def failureAt (c : Controller X Y ACState VCState) (inputs : ℕ → InputValuation X) (n : ℕ) :
    Bool :=
  c.failure (c.stateAt inputs n).1

/-- The selected output trace is realized if there is a human output stream related to the
advised input stream. At each step the selected output is the human output when `active` is
`true`, and the automatic output otherwise. The human relation applies to the whole streams,
including steps where the human output is not selected. -/
def Realizes (c : Controller X Y ACState VCState) (human : HumanBehavior X Y)
    (inputs : ℕ → InputValuation X) (active : ℕ → Bool) (outputs : ℕ → OutputValuation Y) :
    Prop :=
  ∃ humanOut : ℕ → OutputValuation Y,
    human (fun n => (c.stepAt inputs n).humanInput) humanOut ∧
      ∀ n, outputs n = if active n then humanOut n else (c.stepAt inputs n).automaticOutput

/-- Compose with a Mealy human. The product state stores the automatic and advisory state pair
and the human state. A letter consists of the environmental input and `active`; all three
machines advance, with `active` deciding only the emitted output. The state type is finite if
the human state type is finite. -/
def withMealyHuman (c : Controller X Y ACState VCState)
    (hc : MealyMachine HumanState (AdvisedInput X) (OutputValuation Y)) :
    MealyMachine ((ACState × VCState) × HumanState)
      (InputValuation X × Bool) (OutputValuation Y) where
  start := (c.start, hc.start)
  step q letter :=
    let m := c.step q.1 letter.1
    let h := hc.step q.2 m.humanInput
    ((m.nextState, h.1), if letter.2 then h.2 else m.automaticOutput)

/-- For a Mealy human, a trace is realized exactly when the product machine has a run from its
initial state on the paired environmental inputs and activity signals emitting that trace. -/
theorem realizes_mealyHuman_iff (c : Controller X Y ACState VCState)
    (hc : MealyMachine HumanState (AdvisedInput X) (OutputValuation Y))
    (inputs : ℕ → InputValuation X) (active : ℕ → Bool) (outputs : ℕ → OutputValuation Y) :
    c.Realizes (mealyHuman hc) inputs active outputs ↔
      ∃ q : ℕ → (ACState × VCState) × HumanState, q 0 = (c.withMealyHuman hc).start ∧
        ∀ n, (c.withMealyHuman hc).step (q n) (inputs n, active n) = (q (n + 1), outputs n) := by
  unfold Realizes mealyHuman
  constructor
  · rintro ⟨humanOut, ⟨s, hs₀, hs⟩, hout⟩
    refine ⟨fun n => (c.stateAt inputs n, s n), ?_, ?_⟩
    · change (c.start, s 0) = (c.start, hc.start)
      rw [hs₀]
    · intro n
      change (((c.stepAt inputs n).nextState,
        (hc.step (s n) (c.stepAt inputs n).humanInput).1),
        if active n then (hc.step (s n) (c.stepAt inputs n).humanInput).2
        else (c.stepAt inputs n).automaticOutput) =
          (((c.stepAt inputs n).nextState, s (n + 1)), outputs n)
      rw [hs n, hout n]
  · rintro ⟨q, hq₀, hq⟩
    have hmachine (n : ℕ) : (q n).1 = c.stateAt inputs n := by
      induction n with
      | zero => exact congrArg Prod.fst hq₀
      | succ n ih =>
          have hn := congrArg Prod.fst (congrArg Prod.fst (hq n))
          change (c.step (q n).1 (inputs n)).nextState = (q (n + 1)).1 at hn
          rw [ih] at hn
          exact hn.symm
    have hstep (n : ℕ) :
        (c.withMealyHuman hc).step (c.stateAt inputs n, (q n).2) (inputs n, active n) =
          (q (n + 1), outputs n) := by
      rw [← hmachine n]
      exact hq n
    refine ⟨fun n => (hc.step (q n).2 (c.stepAt inputs n).humanInput).2,
      ⟨fun n => (q n).2, congrArg Prod.snd hq₀, ?_⟩, ?_⟩
    · intro n
      exact Prod.ext (congrArg Prod.snd (congrArg Prod.fst (hstep n))) rfl
    · intro n
      exact (congrArg Prod.snd (hstep n)).symm

end Controller

end Cslib.ControlTheory.HumanInTheLoop
