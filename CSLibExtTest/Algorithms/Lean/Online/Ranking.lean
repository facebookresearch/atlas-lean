/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.Online.Ranking

open Cslib.Algorithms.Lean.Online MatchingLowerBound Ranking
open scoped ENNReal

-- Rank is a vertex-to-priority permutation. A three-cycle distinguishes it from its inverse.
private def cycle : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)

example : cycle 1 = 0 := by decide
example : pick cycle [] [2, 0, 1, 1] = some 1 := by decide
example : pick cycle [1] [0, 2, 0] = some 2 := by decide
example : pick cycle [0, 1, 2] [2, 1] = none := by decide
example : pick (Equiv.refl (Fin 0)) [] [] = none := by decide

-- The same rank order is used on the second arrival, and the earlier choice cannot be reused.
example : (matcher cycle).choose [[0, 2, 1]] [0, 1, 2] = some 2 := by decide
example : usedAfter cycle [[0, 1, 2], [0, 1, 2], [1]] = [2, 1] := by decide

-- On this instance the deterministic match count changes with the initially sampled order.
example : matched (matcher (Equiv.refl (Fin 2))) [] [] [[1, 0], [0]] = 1 := by decide
example : matched (matcher (Equiv.swap (0 : Fin 2) 1)) [] [] [[1, 0], [0]] = 2 := by decide

example (p : Equiv.Perm (Fin 3)) : rankLaw 3 p = (6 : ℝ≥0∞)⁻¹ := rankLaw_apply p
example : rankLaw 0 (Equiv.refl (Fin 0)) = 1 := by simp [rankLaw_apply]

-- This is a distribution on whole deterministic policies, not a sampler called at each arrival.
example : ranking 3 = (rankLaw 3).map matcher := rfl
