/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.Play

@[expose] public section

namespace Go
namespace Board
variable {rows cols : Nat}

/-- The executable territory test agrees with a definition using mathematical
reachability, including a nonempty monochromatic stone boundary. -/
theorem mem_territory_iff_reachable (b : Board rows cols) (c : Color) (p : Point rows cols) :
    p ∈ b.territory c ↔ b p = none ∧
      (∃ q, b q = some c ∧ ∃ r, b.colorGraph.Reachable p r ∧ Adjacent r q) ∧
      (∀ q, (∃ r, b.colorGraph.Reachable p r ∧ Adjacent r q) → b q ≠ some c.other) := by
  simp only [mem_territory, mem_component_iff]

theorem stones_territory_disjoint (b : Board rows cols) (c d : Color) :
    Disjoint (b.stones c) (b.territory d) := by
  apply Finset.disjoint_left.mpr
  intro p hs ht
  have occupied := (Finset.mem_filter.mp hs).2
  have empty := b.territory_empty_point ht
  simp [empty] at occupied
end Board

namespace State
variable {rows cols : Nat}

/-- Under the standard pass exemption, every playing position admits a pass,
independently of its repetition history, suicide policy, or board size. -/
theorem exempt_pass_legal (r : Rules) (s : State rows cols)
    (playing : s.phase = .playing) (exempt : r.passRepetition = .exempt) :
    s.Legal r .pass := by
  unfold Legal
  simp [play?, playing, exempt]

theorem finished_rejects_moves (r : Rules) (s : State rows cols) (m : Move rows cols)
    (outcome : Outcome) (finished : s.phase = .finished outcome) :
    s.play? r m = none := by
  simp [play?, finished]

/-- PSK's exact exclusion condition is precisely membership in the board history. -/
theorem psk_repetition_iff (r : Rules) (s : State rows cols) (b : Board rows cols)
    (next : Color) (stoneMove : Bool) (psk : r.ko = .positionalSuperko) :
    s.repetitionForbidden r b next stoneMove ↔ ∃ prev ∈ s.history, prev.board = b := by
  simp [repetitionForbidden, psk]
end State
end Go
