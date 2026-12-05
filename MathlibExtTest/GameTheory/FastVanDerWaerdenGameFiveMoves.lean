/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FastVanDerWaerdenGameFiveMoves
import MathlibExt.GameTheory.FastVanDerWaerdenGameFourMoves
meta import Mathlib.Tactic.Linter.Style -- shake: keep

open MetaMathlibExt.FastVanDerWaerdenGame

-- Generic Figure 6 configuration: the middle and outer gaps are not equal.
example : MakerWinsWithin ({0, 1, 3, 4} : Finset ℕ) 5 ∅ ∅ :=
  makerWinsWithin_five_of_card_eq_four _ (by decide)

-- Example 2, where neither orientation of the generic tree has distinct labels.
example : MakerWinsWithin ({0, 2, 3, 6} : Finset ℕ) 5 ∅ ∅ :=
  makerWinsWithin_five_of_card_eq_four _ (by decide)

-- The reflected exceptional pattern, then dilated and translated.
example : MakerWinsWithin ({7, 13, 15, 19} : Finset ℕ) 5 ∅ ∅ :=
  makerWinsWithin_five_of_card_eq_four _ (by decide)

-- At nonsymmetric four-element sets the new bound is strictly better than four moves.
example (S : Finset ℕ) (hS : S.card = 4)
    (h : ¬ IsSymmetric (S.image (fun s : ℕ ↦ (s : ℚ)))) :
    ¬ MakerWinsWithin S 4 ∅ ∅ ∧ MakerWinsWithin S 5 ∅ ∅ :=
  ⟨fun h₄ ↦ h ((makerWinsWithin_four_iff_isSymmetric S hS).mp h₄),
    makerWinsWithin_five_of_card_eq_four (S := S) (hS := hS)⟩
