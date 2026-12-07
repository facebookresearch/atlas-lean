/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.Spec
public import Domains.Games.Go.Properties

@[expose] public section

/-!
# The current executable Go rules as one game specification

The stone player and the negotiation player are distinct state fields. Proposals
and acceptances alternate negotiation ownership without changing the next stone
player, the board or its superko history. This is one explicit agreement protocol,
not a universal national-rule adjudication procedure.
-/
namespace Go

structure ProtocolState (rows cols : Nat) where
  core : State rows cols
  negotiator : Color

inductive ProtocolAction (rows cols : Nat) where
  | play (move : Move rows cols)
  | propose (marking : Marking rows cols)
  | accept
  | resume
  deriving DecidableEq

namespace ProtocolState
variable {rows cols : Nat}

def initial (toMove : Color := .black) : ProtocolState rows cols :=
  { core := State.initial toMove, negotiator := toMove }

def controller (s : ProtocolState rows cols) : Controller :=
  .player (if s.core.phase = .agreement then s.negotiator else s.core.toMove)

def apply? (r : Rules) (s : ProtocolState rows cols) (a : ProtocolAction rows cols) :
    Option (ProtocolState rows cols) :=
  match a with
  | .play m => (s.core.play? r m).map fun core =>
      { core := core, negotiator := core.toMove }
  | .propose marking => (s.core.propose? s.negotiator marking).map fun core =>
      { core := core, negotiator := s.negotiator.other }
  | .accept => (s.core.accept? r s.negotiator).map fun core =>
      { core := core, negotiator := s.negotiator.other }
  | .resume => s.core.resume?.map fun core =>
      { core := core, negotiator := core.toMove }

theorem finished_rejects_actions (r : Rules) (s : ProtocolState rows cols)
    (a : ProtocolAction rows cols) (outcome : Outcome)
    (finished : s.core.phase = .finished outcome) : s.apply? r a = none := by
  cases a with
  | play m => simp [apply?, State.finished_rejects_moves r s.core m outcome finished]
  | propose marking => simp [apply?, State.propose?, finished]
  | accept => simp [apply?, State.accept?, finished]
  | resume => simp [apply?, State.resume?, finished]

end ProtocolState

/-- The rule parameters are fixed by the specification. A certificate cannot
switch the scoring convention between proposing and accepting a settlement. -/
def Rules.toGameSpec (r : Rules) (rows cols : Nat) : GameSpec where
  State := ProtocolState rows cols
  Action := ProtocolAction rows cols
  Result := Outcome
  controller := ProtocolState.controller
  Step s a t := s.apply? r a = some t
  Terminal s := ∃ o, s.core.phase = .finished o
  ResultAt s o := s.core.phase = .finished o
  terminal_no_step := by
    intro s a t terminal step
    obtain ⟨o, finished⟩ := terminal
    rw [ProtocolState.finished_rejects_actions r s a o finished] at step
    cases step
  result_terminal := fun h => ⟨_, h⟩

end Go
