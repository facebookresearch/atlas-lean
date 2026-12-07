/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.Executable
public import Domains.Games.Go.Properties

@[expose] public section

namespace Go

/-- Stone-play specification for direct final-board scoring. Agreement games
use `Rules.toGameSpec` and its richer protocol instead. -/
abbrev Rules.playoutSpec (r : Rules) (_direct : r.settlement = .scoreFinalBoard)
    (rows cols : Nat) : GameSpec where
  State := State rows cols
  Action := Move rows cols
  Result := Outcome
  controller s := .player s.toMove
  Step s m t := s.play? r m = some t
  Terminal s := ∃ o, s.phase = .finished o
  ResultAt s o := s.phase = .finished o
  terminal_no_step := by
    intro s m t terminal step
    obtain ⟨o, finished⟩ := terminal
    rw [State.finished_rejects_moves r s m o finished] at step
    cases step
  result_terminal := fun h => ⟨_, h⟩

namespace Playout
variable {rows cols : Nat}

def points (rows cols : Nat) : List (Point rows cols) :=
  (List.ofFn (fun row : Fin rows => row)).flatMap fun row =>
    List.ofFn (fun col : Fin cols => (row, col))

@[simp] theorem mem_points (p : Point rows cols) : p ∈ points rows cols := by
  rcases p with ⟨row, col⟩
  simp [points, List.mem_flatMap, List.mem_ofFn]

def moves (rows cols : Nat) : List (Move rows cols) :=
  .pass :: .resign :: (points rows cols).map Move.place

@[simp] theorem mem_moves (m : Move rows cols) : m ∈ moves rows cols := by
  cases m <;> simp [moves]

end Playout

/-- Exact finite legal successors and exact terminal outcomes. No state hashing,
static life/death oracle or restriction on rectangular dimensions is used. -/
def Rules.playoutBackend (r : Rules) (direct : r.settlement = .scoreFinalBoard)
    (rows cols : Nat) : (r.playoutSpec direct rows cols).Executable where
  actions _ := Playout.moves rows cols
  successors s m := (s.play? r m).toList
  actions_complete := fun _ => Playout.mem_moves _
  successors_correct := by
    intro s m t
    cases h : s.play? r m <;> simp [Option.toList, h, eq_comm]
  terminal s := match s.phase with
    | .finished _ => true
    | _ => false
  terminal_correct := by
    intro s
    cases h : s.phase <;> simp [h]
  results s := match s.phase with
    | .finished o => [o]
    | _ => []
  results_correct := by
    intro s o
    cases h : s.phase <;> simp [h, eq_comm]

/-- A win objective with compensation applied to the result. A canonical
zero-komi game can therefore support many score bounds without changing moves. -/
def Outcome.ThresholdWin (color : Color) (komi2 : Int) : Outcome → Prop
  | .scored margin => match color with
      | .black => komi2 < margin
      | .white => margin < komi2
  | .resigned loser => loser = color.other
  | .draw | .noResult => False

instance (color : Color) (komi2 : Int) : DecidablePred (Outcome.ThresholdWin color komi2) := by
  intro outcome
  cases outcome <;> cases color <;> simp only [Outcome.ThresholdWin] <;> infer_instance

/-- Standard win objective; score ties are not silently given to either side. -/
abbrev Outcome.Wins (color : Color) := Outcome.ThresholdWin color 0

end Go
