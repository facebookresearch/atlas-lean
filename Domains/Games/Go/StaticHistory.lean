/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.Play

@[expose] public section

/-! Exact history protection for static mop-up strategies. This is a direct
condition on the recorded boards, rather than an assumed injective hash or a
trusted capture journal. Deriving it from the paper's C1 capture condition and
constructing the actual mop-up strategy are separate obligations. -/
namespace Go.State
variable {rows cols : Nat}

/-- Every historical owner stone in the territory is still present now.
A fresh owner placement there therefore differs from every past board. -/
def territoryProtected (s : State rows cols) (owner : Color)
    (territory : Finset (Point rows cols)) : Prop :=
  ∀ past ∈ s.history, ∀ p ∈ territory,
    past.board p = some owner → s.board p = some owner

instance (s : State rows cols) (owner : Color) (territory : Finset (Point rows cols)) :
    Decidable (s.territoryProtected owner territory) := by
  unfold territoryProtected
  infer_instance

/-- The new point supplies an exact witness against every old board, even
when other stones are simultaneously captured. -/
theorem fresh_of_territory_protected (s : State rows cols) {owner : Color}
    {territory : Finset (Point rows cols)} (protection : s.territoryProtected owner territory)
    {p : Point rows cols} (inside : p ∈ territory) (newPoint : s.board p ≠ some owner)
    {b : Board rows cols} (placed : b p = some owner) (next : Color) :
    ¬s.repetitionForbidden Rules.sanko b next true := by
  change ¬∃ past ∈ s.history, past.board = b
  rintro ⟨past, member, equal⟩
  exact newPoint (protection past member p inside (by simpa [equal] using placed))

/-- Historical protection is preserved by any transition retaining the
owner's territory stones. The newly appended board is protected reflexively. -/
theorem territory_protected_push {s : State rows cols} {owner : Color}
    {territory : Finset (Point rows cols)} (protection : s.territoryProtected owner territory)
    {b : Board rows cols} (retained : ∀ p ∈ territory,
      s.board p = some owner → b p = some owner) (next : Color) (mover : Option Color) :
    ({ s with
      board := b
      history := { board := b, toMove := next, stoneMover := mover } :: s.history } :
      State rows cols).territoryProtected owner territory := by
  intro past member p inside occupied
  rcases List.mem_cons.mp member with equal | old
  · subst past
    exact occupied
  · exact retained p inside (protection past old p inside occupied)

/-- Once the ordinary capture/suicide calculation succeeds, exact territory
protection removes the PSK obstruction to the proposed owner placement. -/
theorem legal_place_of_territory_protected (s : State rows cols)
    (playing : s.phase = .playing) {territory : Finset (Point rows cols)}
    (protection : s.territoryProtected s.toMove territory)
    {p : Point rows cols} (inside : p ∈ territory) (empty : s.board p = none)
    {b : Board rows cols} {prisoners : Prisoners}
    (stone : s.stoneResult? Rules.sanko p = some (b, prisoners))
    (placed : b p = some s.toMove) :
    s.play? Rules.sanko (.place p) = some (s.advance Rules.sanko b prisoners false) := by
  have fresh := s.fresh_of_territory_protected protection inside
    (by simp [empty]) placed s.toMove.other
  simp [State.play?, playing, stone, fresh]

end Go.State
