/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.Properties

@[expose] public section

namespace Go
namespace Board
variable {rows cols : Nat}

/-- Area counting never awards a point twice to the same color. -/
theorem area_score_le (b : Board rows cols) (c : Color) :
    (b.stones c).card + (b.territory c).card ≤ rows * cols := by
  calc
    _ = (b.stones c ∪ b.territory c).card :=
      (Finset.card_union_of_disjoint (b.stones_territory_disjoint c c)).symm
    _ ≤ (Finset.univ : Finset (Point rows cols)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = rows * cols := by simp [Point]

end Board

/-- A global upper and lower bound for direct area scores, independent of ko,
life/death, prisoners and the reachability of the input board. -/
theorem area_margin_bounds {rows cols : Nat} (r : Rules) (area : r.scoring = .area)
    (b : Board rows cols) (p : Prisoners) (neutral : Finset (Point rows cols)) :
    -(2 * (rows * cols : Nat) : Int) - r.komi2 ≤ margin2 r b p neutral ∧
    margin2 r b p neutral ≤ (2 * (rows * cols : Nat) : Int) - r.komi2 := by
  have black := b.area_score_le .black
  have white := b.area_score_le .white
  unfold margin2 rawScore
  rw [area]
  dsimp only
  omega

end Go
