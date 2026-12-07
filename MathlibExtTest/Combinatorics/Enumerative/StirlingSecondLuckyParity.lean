/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.StirlingFirstUnluckyRun

/-! # Boundary cases for the parity of the second lucky car -/

open MetaMathlibExt

-- In 2211 the second lucky car is 3, the first index strictly beyond n = 2.
example : let w : Fin 4 → ℕ := ![2, 2, 1, 1]
    IsStirlingPermutation 2 w ∧ stirlingLuckySet (n := 2) w = {1, 3} ∧ Odd 3 := by
  dsimp only
  have hw : IsStirlingPermutation 2 ![2, 2, 1, 1] := by decide
  exact ⟨hw, by decide, stirling_second_lucky_odd 2 _ hw 3 (by decide) (by decide) (by decide)⟩

-- The strict bound matters: in 1221 the second lucky car is 2 = n, which is even.
example : let w : Fin 4 → ℕ := ![1, 2, 2, 1]
    IsStirlingPermutation 2 w ∧ stirlingLuckySet (n := 2) w = {1, 2} ∧ Even (2 : ℕ) := by
  dsimp only
  exact ⟨by decide, by decide, ⟨1, rfl⟩⟩

-- The rank matters too: in 133221 car 4 is lucky and beyond n = 3, but it is third.
example : let w : Fin 6 → ℕ := ![1, 3, 3, 2, 2, 1]
    IsStirlingPermutation 3 w ∧ stirlingLuckySet (n := 3) w = {1, 2, 4} ∧ Even (4 : ℕ) := by
  dsimp only
  exact ⟨by decide, by decide, ⟨2, rfl⟩⟩
