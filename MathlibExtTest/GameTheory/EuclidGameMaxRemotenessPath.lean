/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.EuclidGameGoldenRemoteness

/-!
# Tests for maximal-remoteness paths in Euclid

The two-step path from $(1,1)$ to $(3,2)$ changes direction and has remoteness two. The path
that repeats the right step reaches $(3,1)$, whose remoteness is only one.
-/

namespace MetaMathlibExt

open SpragueGrundy

local notation "R" => smithRemoteness euclidGame

private theorem remoteness_three_two : R (3, 2) = 2 := by
  have hr : R (1, 1) = 0 := by
    simpa using euclid_smithRemoteness_of_nearby_piles (m := 1) (n := 1)
      (by decide) (by decide) (by decide) (by decide)
  have hp : R (1, 2) = 1 := by
    rw [euclid_smithRemoteness_of_nearby_piles (by decide) (by decide) (by decide) (by decide),
      ite_eq_left (by decide : 1 < (2 : ℕ)), hr]
  rw [euclid_smithRemoteness_of_nearby_piles (by decide) (by decide) (by decide) (by decide),
    ite_eq_right (by decide : ¬ 3 < (2 : ℕ)), ite_eq_left (by decide : 2 < (3 : ℕ)), hp]

-- Compute the folded endpoint, its remoteness, and the directions independently.
example :
    let w := [false, true]
    let p := w.foldl (fun q b => if b then (q.1 + q.2, q.2) else (q.1, q.1 + q.2)) (1, 1)
    R p = w.length ∧ w[0]! ≠ w[1]! :=
  ⟨remoteness_three_two, by decide⟩

private theorem moves_three_one :
    euclidGame.moves (3, 1) = ({(1, 1), (2, 1)} : Finset (ℕ × ℕ)) := by
  refine Finset.ext (α := ℕ × ℕ) fun q => (mem_euclidGame_moves_iff (q := q)).trans ?_
  rw [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨-, j, hj, hmul, rfl⟩ | ⟨-, j, hj, hmul, -⟩)
    · have hj' : j = 1 ∨ j = 2 := by omega
      rcases hj' with rfl | rfl <;> decide
    · omega
  · rintro (rfl | rfl)
    · exact Or.inl ⟨by decide, 2, by decide, by decide, rfl⟩
    · exact Or.inl ⟨by decide, 1, by decide, by decide, rfl⟩

-- Repeating the right step gives a legal direct move to the root, so remoteness drops to one.
example :
    let w := [true, true]
    let p := w.foldl (fun q b => if b then (q.1 + q.2, q.2) else (q.1, q.1 + q.2)) (1, 1)
    R p = 1 ∧ w[0]! = w[1]! := by
  have hr : R (1, 1) = 0 := by
    simpa using euclid_smithRemoteness_of_nearby_piles (m := 1) (n := 1)
      (by decide) (by decide) (by decide) (by decide)
  have hp : R (2, 1) = 1 := by
    rw [euclid_smithRemoteness_of_nearby_piles (by decide) (by decide) (by decide) (by decide),
      ite_eq_right (by decide : ¬ 2 < (1 : ℕ)), ite_eq_left (by decide : 1 < (2 : ℕ)), hr]
  refine ⟨?_, rfl⟩
  show R (3, 1) = 1
  have himage : (euclidGame.moves (3, 1)).image R = {0, 1} := by
    rw [moves_three_one]
    calc
      _ = {R (1, 1), R (2, 1)} :=
        (Finset.image_insert (α := ℕ × ℕ) R (1, 1) {(2, 1)}).trans
          (congrArg (insert (R (1, 1))) (Finset.image_singleton (α := ℕ × ℕ) R (2, 1)))
      _ = _ := by rw [hr, hp]
  rw [smithRemoteness_eq euclidGame (3, 1), himage]
  decide

-- Client example with maximal remoteness established by an independent computation.
example : ([false, true] : List Bool)[0]! ≠ ([false, true] : List Bool)[1]! :=
  max_remoteness_path_alternates [false, true] remoteness_three_two 0 (by decide)

end MetaMathlibExt
