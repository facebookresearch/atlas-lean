/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.Termination

@[expose] public section

/-! The paper's C2 safeguard, interpreted in the actual Sanko pass transition.
It guarantees an opponent pass does not stop play before the owner can respond.
It does not itself establish any mop-up strategy or score. -/
namespace Go.State
variable {rows cols : Nat}

def staticContinuesFor (s : State rows cols) (owner : Color) : Prop :=
  ¬(s.consecutivePasses = 1 ∧ s.toMove ≠ owner)

instance (s : State rows cols) (owner : Color) : Decidable (s.staticContinuesFor owner) := by
  unfold staticContinuesFor
  infer_instance

theorem pass_zero_keeps_playing {s t : State rows cols} (playing : s.phase = .playing)
    (passes : s.consecutivePasses = 0) (step : s.play? Rules.sanko .pass = some t) :
    t.phase = .playing := by
  have generated : s.advance Rules.sanko s.board s.prisoners true = t := by
    simpa [play?, playing, Rules.sanko] using step
  rw [←generated, advance_pass_sanko]
  simp [passes, pushed, playing]

/-- The pass-count bound is explicit: arbitrary forged playing states need
not satisfy the invariant of reachable Sanko play. -/
theorem safe_opponent_pass_keeps_playing {s t : State rows cols} {owner : Color}
    (playing : s.phase = .playing) (bounded : s.consecutivePasses ≤ 1)
    (opponent : s.toMove ≠ owner) (safe : s.staticContinuesFor owner)
    (step : s.play? Rules.sanko .pass = some t) : t.phase = .playing := by
  have passes : s.consecutivePasses = 0 := by
    have notOne : s.consecutivePasses ≠ 1 := fun h => safe ⟨h, opponent⟩
    omega
  exact pass_zero_keeps_playing playing passes step

/-- Without C2, the opponent can end the game on the current board score.
Any stronger static score claim needs to address this actual terminal outcome. -/
theorem pass_one_scores_current_board {s t : State rows cols}
    (playing : s.phase = .playing) (passes : s.consecutivePasses = 1)
    (step : s.play? Rules.sanko .pass = some t) :
    t.phase = .finished (.scored (margin2 Rules.sanko s.board s.prisoners)) := by
  have generated : s.advance Rules.sanko s.board s.prisoners true = t := by
    simpa [play?, playing, Rules.sanko] using step
  rw [←generated, advance_pass_sanko]
  simp [passes, closePlay, Rules.sanko, pushed]

end Go.State
