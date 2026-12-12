/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.PureEyeScoring

@[expose] public section

/-! Exact boards, pass counts, turns, histories and phases after Sanko moves.
These connect the static board lemmas to complete game-state transitions. -/
namespace Go.State
variable {rows cols : Nat}

structure SankoStoneFacts (s t : State rows cols) (played : Point rows cols) : Prop where
  empty : s.board played = none
  board : t.board = s.board.placeAndCapture s.toMove played
  liberty : (t.board.liberties (t.board.component played)).Nonempty
  phase : t.phase = .playing
  toMove : t.toMove = s.toMove.other
  passes : t.consecutivePasses = 0
  history : t.history =
    { board := t.board, toMove := t.toMove, stoneMover := some s.toMove } :: s.history

theorem sanko_stone_facts {s t : State rows cols} {played : Point rows cols}
    (step : s.play? Rules.sanko (.place played) = some t) : SankoStoneFacts s t played := by
  have playing := (stone_step_facts step).1
  cases result : s.stoneResult? Rules.sanko played with
  | none => simp [play?, playing, result] at step
  | some pair =>
      obtain ⟨b, prisoners⟩ := pair
      by_cases repeated : s.repetitionForbidden Rules.sanko b s.toMove.other true
      · simp [play?, playing, result, repeated] at step
      · have generated : s.advance Rules.sanko b prisoners false = t := by
          simpa [play?, playing, result, repeated] using step
        have target : t = s.pushed b prisoners false := by
          simpa only [advance_stone_sanko] using generated.symm
        obtain ⟨empty, board, liberty⟩ := stone_result_sanko_facts result
        rw [target]
        exact ⟨empty, board, liberty, playing, rfl, rfl, rfl⟩

structure SankoPassFacts (s t : State rows cols) : Prop where
  board : t.board = s.board
  toMove : t.toMove = s.toMove.other
  passes : t.consecutivePasses = s.consecutivePasses + 1
  history : t.history = { board := t.board, toMove := t.toMove, stoneMover := none } :: s.history
  phase : t.phase = if 2 ≤ s.consecutivePasses + 1 then
    .finished (.scored (margin2 Rules.sanko s.board s.prisoners)) else .playing

theorem sanko_pass_facts {s t : State rows cols} (playing : s.phase = .playing)
    (step : s.play? Rules.sanko .pass = some t) : SankoPassFacts s t := by
  have generated : s.advance Rules.sanko s.board s.prisoners true = t := by
    simpa [play?, playing, Rules.sanko] using step
  rw [←generated, advance_pass_sanko]
  split <;> constructor <;> simp_all [closePlay, Rules.sanko, pushed]

theorem sanko_resign_target {s t : State rows cols} (playing : s.phase = .playing)
    (step : s.play? Rules.sanko .resign = some t) :
    t = { s with phase := .finished (.resigned s.toMove) } := by
  simpa [play?, playing] using step.symm

/-- The exact appended board protects itself; older protected owner stones
remain protected when the move retains them. -/
theorem territory_protected_of_push {s t : State rows cols} {owner : Color}
    {territory : Finset (Point rows cols)} (protection : s.territoryProtected owner territory)
    (retained : ∀ p ∈ territory, s.board p = some owner → t.board p = some owner)
    (next : Color) (mover : Option Color)
    (history : t.history = { board := t.board, toMove := next, stoneMover := mover } :: s.history) :
    t.territoryProtected owner territory := by
  intro past member p inside occupied
  rw [history] at member
  rcases List.mem_cons.mp member with equal | old
  · subst past
    exact occupied
  · exact retained p inside (protection past old p inside occupied)

theorem sanko_step_territory_protected {s t : State rows cols} {m : Move rows cols}
    {owner : Color} {territory : Finset (Point rows cols)}
    (playing : s.phase = .playing) (protection : s.territoryProtected owner territory)
    (step : s.play? Rules.sanko m = some t)
    (retained : ∀ p ∈ territory, s.board p = some owner → t.board p = some owner) :
    t.territoryProtected owner territory := by
  cases m with
  | place p =>
      have facts := sanko_stone_facts step
      exact territory_protected_of_push protection retained t.toMove (some s.toMove) facts.history
  | pass =>
      have facts := sanko_pass_facts playing step
      exact territory_protected_of_push protection retained t.toMove none facts.history
  | resign =>
      rw [sanko_resign_target playing step]
      exact protection

end Go.State
