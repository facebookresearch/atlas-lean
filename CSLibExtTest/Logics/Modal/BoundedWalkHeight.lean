/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.BoundedWalkHeight

open Cslib.Modal

-- An infinite carrier with just the two edges 2 → 1 → 0.
private def shortChain : KripkeModel Nat Unit where
  nonempty_world := ⟨0⟩
  rel x y := x = y + 1 ∧ x ≤ 2
  valuation _ _ := False

private theorem decreases {x y : Nat} (edge : shortChain.rel x y) : min y 2 < min x 2 := by
  have hx : x ≤ 2 := edge.2
  have he : x = y + 1 := edge.1
  have hy : y ≤ 2 := by omega
  simpa only [Nat.min_eq_left hx, Nat.min_eq_left hy] using (show y < x by omega)

private theorem noThree : ∀ x, ¬ shortChain.HasWalkLength 3 x :=
  (shortChain.exists_boundedRank_iff_noWalk 3).mp
    ⟨fun x => min x 2, fun x => Nat.lt_succ_of_le (Nat.min_le_right x 2),
      fun _ _ edge => decreases edge⟩

private theorem twoSteps : shortChain.HasWalkLength 2 2 :=
  ⟨1, ⟨rfl, by decide⟩, 0, ⟨rfl, by decide⟩, trivial⟩

private theorem bounded (x : Nat) : ∃ n, ¬ shortChain.HasWalkLength n x := ⟨3, noThree x⟩

example : shortChain.walkHeight bounded 2 = 2 := by
  apply le_antisymm
  · exact shortChain.walkHeight_le_rank bounded (fun x => min x 2) (fun _ _ e => decreases e) 2
  · exact (shortChain.hasWalkLength_iff_le_walkHeight bounded 2 2).mp twoSteps

example : shortChain.walkHeight bounded 10 = 0 := by
  have noEdge : ¬ shortChain.HasWalkLength 1 10 := by
    rintro ⟨_, edge, _⟩
    exact (by decide : ¬ (10 : Nat) ≤ 2) edge.2
  have noOne (h : 1 ≤ shortChain.walkHeight bounded 10) : False :=
    noEdge ((shortChain.hasWalkLength_iff_le_walkHeight bounded 1 10).mpr h)
  by_contra h
  exact noOne (Nat.pos_of_ne_zero h)

example : ¬ ∃ rank : Nat → Nat, (∀ x, rank x < 2) ∧
    ∀ ⦃x y⦄, shortChain.rel x y → rank y < rank x := by
  intro h
  exact (shortChain.exists_boundedRank_iff_noWalk 2).mp h 2 twoSteps
