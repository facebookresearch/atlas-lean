/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.StirlingLuckyDisplacement

open MetaMathlibExt

-- In 133221 the repeated values are 3, 2, 1, and three cars park at their preference.
example : let w : Fin 6 → ℕ := ![1, 3, 3, 2, 2, 1]
    (stirlingLuckySet (n := 3) w).card = 3 := by
  dsimp only
  apply (stirlingLuckySet_card_eq_iff 3 _ (by decide +kernel)).mpr
  decide +kernel

-- Repeating 1 before 2 precludes extreme luck. Check the specific second positions.
example : let w : Fin 4 → ℕ := ![1, 1, 2, 2]
    (stirlingLuckySet (n := 2) w).card ≠ 2 := by
  dsimp only
  intro hl
  have h := (stirlingLuckySet_card_eq_iff 2 _ (by decide +kernel)).mp hl 1 3
    ⟨0, by decide, rfl⟩ ⟨2, by decide, rfl⟩ (by decide)
  exact (by decide : ¬ (2 < (1 : ℕ))) h

example : (stirlingLuckySet (n := 0) (Fin.elim0 : Fin 0 → ℕ)).card = 0 := by
  apply (stirlingLuckySet_card_eq_iff 0 _ (by simp [IsStirlingPermutation])).mpr
  intro a
  exact a.elim0
