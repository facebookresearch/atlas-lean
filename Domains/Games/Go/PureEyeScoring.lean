/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.PureEyePreservation
public import Domains.Games.Go.ScoreBounds

@[expose] public section

/-! Actual area-score guarantees for cleared pure-eye families. No room is
scored as territory while it still contains opponent stones. -/
namespace Go.Board
variable {rows cols : Nat}

/-- Black and White area together cannot count more than the board's points. -/
theorem area_score_total_le (b : Board rows cols) :
    (b.stones .black).card + (b.territory .black).card +
      ((b.stones .white).card + (b.territory .white).card) ≤ rows * cols := by
  have disjoint : Disjoint (b.stones .black ∪ b.territory .black)
      (b.stones .white ∪ b.territory .white) := by
    apply Finset.disjoint_left.mpr
    intro p black white
    rcases Finset.mem_union.mp black with black | black
    · rcases Finset.mem_union.mp white with white | white
      · have bColor := (Finset.mem_filter.mp black).2
        have wColor := (Finset.mem_filter.mp white).2
        simp [bColor] at wColor
      · exact Finset.disjoint_left.mp (b.stones_territory_disjoint .black .white) black white
    · rcases Finset.mem_union.mp white with white | white
      · exact Finset.disjoint_left.mp (b.stones_territory_disjoint .white .black) white black
      · exact Finset.disjoint_left.mp (b.territory_disjoint .black) black white
  calc
    _ = (b.stones .black ∪ b.territory .black).card +
        (b.stones .white ∪ b.territory .white).card := by
      rw [Finset.card_union_of_disjoint (b.stones_territory_disjoint .black .black),
        Finset.card_union_of_disjoint (b.stones_territory_disjoint .white .white)]
    _ = ((b.stones .black ∪ b.territory .black) ∪
        (b.stones .white ∪ b.territory .white)).card :=
      (Finset.card_union_of_disjoint disjoint).symm
    _ ≤ (Finset.univ : Finset (Point rows cols)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = rows * cols := by simp [Point]

end Go.Board

namespace Go.PureEyeFamily
variable {rows cols : Nat}

def Clear (g : Geometry rows cols) (owner : Color) (b : Board rows cols) : Prop :=
  ∀ p ∈ g.territory, b p ≠ some owner.other

instance (g : Geometry rows cols) (owner : Color) : DecidablePred (Clear g owner) := by
  intro b
  unfold Clear
  infer_instance

/-- Empty components cannot leave a room through its owner-colored boundary. -/
theorem empty_component_in_room {b : Board rows cols} {owner : Color}
    {room wall : Finset (Point rows cols)}
    (boundary : ∀ p ∈ room, ∀ q, Adjacent p q → q ∉ room → q ∈ wall)
    (wallColor : ∀ p ∈ wall, b p = some owner)
    {seed : Point rows cols} (inside : seed ∈ room) (empty : b seed = none) :
    b.component seed ⊆ room := by
  have bounded : b.component seed ⊆ room.filter (fun p => b p = none) := by
    apply b.component_subset_of_closed
    · exact Finset.mem_filter.mpr ⟨inside, empty⟩
    · intro p member q edge
      obtain ⟨pRoom, pEmpty⟩ := Finset.mem_filter.mp member
      have qEmpty : b q = none := edge.2.symm.trans pEmpty
      have qRoom : q ∈ room := by
        by_contra outside
        have color := wallColor q (boundary p pRoom q edge.1 outside)
        rw [qEmpty] at color
        cases color
      exact Finset.mem_filter.mpr ⟨qRoom, qEmpty⟩
  intro p member
  exact (Finset.mem_filter.mp (bounded member)).1

theorem cleared_empty_is_territory {g : Geometry rows cols} {b : Board rows cols} {owner : Color}
    (holds : Holds g owner b) (clear : Clear g owner b)
    {room : Finset (Point rows cols)} (chosen : room ∈ g.rooms)
    {p : Point rows cols} (inside : p ∈ room) (empty : b p = none) :
    p ∈ b.territory owner := by
  have bounded := empty_component_in_room (g.boundary room chosen)
    (fun _ h => wall_color holds h) inside empty
  apply (b.mem_territory owner p).mpr
  refine ⟨empty, ?_, ?_⟩
  · obtain ⟨core, coreChosen, q, qCore, adjacent⟩ := g.vital room chosen p inside
    exact ⟨q, wall_color holds (Finset.mem_biUnion.mpr ⟨core, coreChosen, qCore⟩),
      p, b.root_mem_flood p _, adjacent⟩
  · intro q neighbor
    obtain ⟨r, rChain, adjacent⟩ := neighbor
    by_cases qRoom : q ∈ room
    · exact clear q (Finset.mem_biUnion.mpr ⟨room, chosen, qRoom⟩)
    · intro opponent
      have own := wall_color holds (g.boundary room chosen r (bounded rChain) q adjacent qRoom)
      exact owner.other_ne (Option.some.inj (opponent.symm.trans own))

theorem secure_points_in_area {g : Geometry rows cols} {b : Board rows cols} {owner : Color}
    (holds : Holds g owner b) (clear : Clear g owner b) :
    g.securePoints ⊆ b.stones owner ∪ b.territory owner := by
  intro p member
  rcases Finset.mem_union.mp member with wall | territory
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, wall_color holds wall⟩)
  · obtain ⟨room, chosen, inside⟩ := Finset.mem_biUnion.mp territory
    cases color : b p with
    | none => exact Finset.mem_union_right _ (cleared_empty_is_territory holds clear chosen inside color)
    | some c =>
        by_cases own : c = owner
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [own] using color⟩)
        · have other : c = owner.other := by cases c <;> cases owner <;> simp_all [Color.other]
          exact False.elim (clear p (Finset.mem_biUnion.mpr ⟨room, chosen, inside⟩)
            (by simpa [other] using color))

theorem secure_area_le {g : Geometry rows cols} {b : Board rows cols} {owner : Color}
    (holds : Holds g owner b) (clear : Clear g owner b) :
    g.securePoints.card ≤ (b.stones owner).card + (b.territory owner).card := by
  calc
    _ ≤ (b.stones owner ∪ b.territory owner).card := Finset.card_le_card (secure_points_in_area holds clear)
    _ = _ := Finset.card_union_of_disjoint (b.stones_territory_disjoint owner owner)

/-- Worst-case score arithmetic, with compensation represented in the goal. -/
def AreaSufficient (g : Geometry rows cols) (owner : Color) (komi2 : Int) : Prop :=
  match owner with
  | .black => 2 * (rows * cols : Nat) + komi2 < 4 * (g.securePoints.card : Int)
  | .white => 2 * (rows * cols : Nat) < 4 * (g.securePoints.card : Int) + komi2

theorem cleared_score_wins {g : Geometry rows cols} {b : Board rows cols} {owner : Color}
    (holds : Holds g owner b) (clear : Clear g owner b) (komi2 : Int)
    (enough : AreaSufficient g owner komi2) (prisoners : Prisoners) :
    Outcome.ThresholdWin owner komi2 (.scored (margin2 Rules.sanko b prisoners)) := by
  have secured := secure_area_le holds clear
  have total := b.area_score_total_le
  cases owner <;> simp only [AreaSufficient] at enough
  all_goals simp only [Outcome.ThresholdWin, margin2, rawScore, Rules.sanko]
  all_goals omega

end Go.PureEyeFamily
