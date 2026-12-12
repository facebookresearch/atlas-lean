/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.Scoring

@[expose] public section

namespace Go

inductive Outcome where
  | scored (margin2 : Int)
  | resigned (loser : Color)
  | draw
  | noResult
  deriving DecidableEq, Repr

inductive Phase where
  | playing | agreement | finished (outcome : Outcome)
  deriving DecidableEq, Repr, Inhabited

structure Snapshot (rows cols : Nat) where
  board : Board rows cols
  toMove : Color
  /-- Used only by natural SSK. Initial positions and passes have no stone mover. -/
  stoneMover : Option Color := none

structure Marking (rows cols : Nat) where
  dead : Finset (Point rows cols) := ∅
  neutral : Finset (Point rows cols) := ∅
  deriving DecidableEq

structure Proposal (rows cols : Nat) where
  marking : Marking rows cols
  acceptedBlack : Bool := false
  acceptedWhite : Bool := false
  deriving DecidableEq

structure State (rows cols : Nat) where
  board : Board rows cols
  toMove : Color := .black
  /-- Newest first, including the current position and the initial position. -/
  history : List (Snapshot rows cols)
  consecutivePasses : Nat := 0
  prisoners : Prisoners := {}
  phase : Phase := .playing
  proposal : Option (Proposal rows cols) := none

namespace State
variable {rows cols : Nat}

/-- A setup position (e.g. handicap stones) is part of the repetition history.
Compensation and the next player remain explicit game parameters. -/
def fromBoard (board : Board rows cols) (toMove : Color := .black) : State rows cols :=
  { board := board, toMove := toMove,
    history := [{ board := board, toMove := toMove }] }

def initial (toMove : Color := .black) : State rows cols :=
  fromBoard Board.empty toMove

/-- Exact extensional board equality; there are no hash-based legality decisions. -/
def repetitionForbidden (r : Rules) (s : State rows cols)
    (b : Board rows cols) (next : Color) (stoneMove : Bool) : Prop :=
  match r.ko with
  | .none => False
  | .simple => ∃ prev ∈ (s.history.drop 1).take 1, prev.board = b
  | .positionalSuperko => ∃ prev ∈ s.history, prev.board = b
  | .situationalSuperko => ∃ prev ∈ s.history, prev.board = b ∧ prev.toMove = next
  | .naturalSituationalSuperko => stoneMove = true ∧
      ∃ prev ∈ s.history, prev.board = b ∧ prev.stoneMover = some s.toMove

instance (r : Rules) (s : State rows cols) (b : Board rows cols) (next : Color)
    (stoneMove : Bool) : Decidable (s.repetitionForbidden r b next stoneMove) := by
  unfold repetitionForbidden
  cases r.ko <;> infer_instance

def situationRepeated (s : State rows cols) (b : Board rows cols) (next : Color) : Prop :=
  ∃ prev ∈ s.history, prev.board = b ∧ prev.toMove = next

instance (s : State rows cols) (b : Board rows cols) (next : Color) :
    Decidable (s.situationRepeated b next) := by unfold situationRepeated; infer_instance

def closePlay (r : Rules) (s : State rows cols) : State rows cols :=
  match r.settlement with
  | .scoreFinalBoard => { s with phase := .finished (.scored (margin2 r s.board s.prisoners)) }
  | .agreement => { s with phase := .agreement, proposal := none }

def advance (r : Rules) (s : State rows cols) (b : Board rows cols)
    (prisoners : Prisoners) (pass : Bool) : State rows cols := Id.run do
  let next := s.toMove.other
  let passes := if pass then s.consecutivePasses + 1 else 0
  let t : State rows cols :=
    { s with
      board := b
      toMove := next
      consecutivePasses := passes
      prisoners := prisoners
      proposal := none
      history := { board := b, toMove := next, stoneMover := if pass then none else some s.toMove } :: s.history }
  if pass = false ∧ s.situationRepeated b next then
    match r.cycle with
    | .drawOnSituationRepeat => return { t with phase := .finished .draw }
    | .noResultOnSituationRepeat => return { t with phase := .finished .noResult }
    | .continuePlay => pure ()
  if passes ≥ r.passesToEnd ∧ (r.lastPassMustBeWhite = false ∨ s.toMove = .white) then
    return t.closePlay r
  return t

/-- Capture the adjacent enemy chains, then resolve self-capture, before ko checks. -/
def stoneResult? (r : Rules) (s : State rows cols) (p : Point rows cols) :
    Option (Board rows cols × Prisoners) := do
  if s.board p ≠ none then none else do
    let placed := s.board.set p (some s.toMove)
    let enemy := placed.capturedBy s.toMove p
    let afterCapture := placed.erase enemy
    let own := afterCapture.component p
    let noLiberties := afterCapture.liberties own = ∅
    if noLiberties ∧ (r.suicide = .forbidden ∨
        (r.suicide = .multiStoneOnly ∧ own.card ≤ 1)) then none else do
      let finalBoard := if noLiberties then afterCapture.erase own else afterCapture
      let prisoners := s.prisoners.add s.toMove enemy.card
      let prisoners := if noLiberties then prisoners.add s.toMove.other own.card else prisoners
      return (finalBoard, prisoners)

end State

inductive Move (rows cols : Nat) where
  | place (p : Point rows cols)
  | pass
  | resign
  deriving DecidableEq, Repr

namespace State
variable {rows cols : Nat}

def play? (r : Rules) (s : State rows cols) (move : Move rows cols) :
    Option (State rows cols) := do
  if s.phase ≠ .playing then none else
    match move with
    | .resign => some { s with phase := .finished (.resigned s.toMove) }
    | .pass =>
        if r.passRepetition = .checked ∧
            s.repetitionForbidden r s.board s.toMove.other false then none else
          let prisoners := if r.passStones then s.prisoners.add s.toMove.other 1 else s.prisoners
          some (s.advance r s.board prisoners true)
    | .place p => do
        let (b, prisoners) ← s.stoneResult? r p
        if s.repetitionForbidden r b s.toMove.other true then none else
          some (s.advance r b prisoners false)

def Legal (r : Rules) (s : State rows cols) (m : Move rows cols) : Prop :=
  ∃ t, s.play? r m = some t

/-- A proposed dead set is not a theorem that its stones are dead. It is an
agreement payload. Every marked dead point must contain a stone, and every
neutral point must be empty after removal. -/
def validMarking (s : State rows cols) (m : Marking rows cols) : Prop :=
  (∀ p ∈ m.dead, s.board p ≠ none) ∧
  (∀ p ∈ m.neutral, s.board.erase m.dead p = none)

instance (s : State rows cols) (m : Marking rows cols) : Decidable (s.validMarking m) := by
  unfold validMarking; infer_instance

def settledPrisoners (s : State rows cols) (m : Marking rows cols) : Prisoners :=
  { black := s.prisoners.black + (m.dead.filter (fun p => s.board p = some .white)).card,
    white := s.prisoners.white + (m.dead.filter (fun p => s.board p = some .black)).card }

def propose? (s : State rows cols) (actor : Color) (m : Marking rows cols) :
    Option (State rows cols) :=
  if s.phase = .agreement ∧ s.validMarking m then
    some { s with proposal := some { marking := m, acceptedBlack := decide (actor = .black), acceptedWhite := decide (actor = .white) } }
  else none

def accept? (r : Rules) (s : State rows cols) (actor : Color) : Option (State rows cols) := do
  if s.phase ≠ .agreement then none else do
    let proposal ← s.proposal
    let proposal := match actor with
      | .black => { proposal with acceptedBlack := true }
      | .white => { proposal with acceptedWhite := true }
    let t := { s with proposal := some proposal }
    if proposal.acceptedBlack ∧ proposal.acceptedWhite then
      let b := s.board.erase proposal.marking.dead
      let prisoners := s.settledPrisoners proposal.marking
      some { t with
        board := b
        prisoners := prisoners
        phase := .finished (.scored (margin2 r b prisoners proposal.marking.neutral)) }
    else some t

/-- Resume from the unchanged stopped board, retaining repetition history and
next player; clearing the pass counter starts a fresh stopping sequence. -/
def resume? (s : State rows cols) : Option (State rows cols) :=
  if s.phase = .agreement then
    some { s with phase := .playing, consecutivePasses := 0, proposal := none }
  else none

end State
end Go
