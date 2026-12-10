/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Chomp

open MathlibExt.GameTheory.Chomp MetaMathlibExt.SpragueGrundy

-- The lower-left square is not an available move, even when it is the entire rectangle.
example : IsP (game 0 0) (game 0 0).start := by
  apply (isP_iff _ _).mpr
  have h : (game 0 0).moves (game 0 0).start = ∅ := by unfold game; decide
  simp [h]

-- On a single row of length three, biting the square next to the inedible corner ends play.
example : (∅ : Finset (Fin 3 × Fin 1)) ∈ (game 2 0).moves (game 2 0).start := by
  unfold game
  decide

-- A one-column remainder inside a larger board: only the square above the corner is edible.
example : ¬ IsP (game 2 2) ({(0, 1)} : Finset (Fin 3 × Fin 3)) := by
  let t : Fin 3 × Fin 3 := (0, 1)
  have board : (Finset.univ.filter (· ≤ t)).erase (0, 0) = {t} := by decide
  simpa only [board] using not_isP_rectangle t (by decide)
