/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LucasLeonardoBraceletCount
import Mathlib.Tactic.NormNum

open MetaMathlibExt MetaMathlibExt.LucasLeonardoBracelets

-- Count from the tile decomposition alone, without using the Lucas–Leonardo numbers.
private theorem card_zero : Nat.card (lucasLeonardoBracelets 2 0) = 0 :=
  Nat.card_of_isEmpty

private theorem card_one : Nat.card (lucasLeonardoBracelets 2 1) = 1 := by
  rw [Nat.card_congr (splitLast 2 1)]
  norm_num [Nat.card_subtype_true, card_zero, Nat.card_eq_fintype_card]

-- With two cells there is just the all-squares bracelet.
private theorem card_two : Nat.card (lucasLeonardoBracelets 2 2) = 1 := by
  rw [Nat.card_congr (splitLast 2 2)]
  norm_num [Nat.card_subtype_true, card_zero, card_one]

-- At length three there are the all-squares bracelet, three mino phases, and six short tiles.
private theorem card_three : Nat.card (lucasLeonardoBracelets 2 3) = 10 := by
  rw [Nat.card_congr (splitLast 2 3)]
  norm_num [Nat.card_subtype_true, card_zero, card_two]

-- Figure 4: ten bracelets end in a square, one is a square followed by a mino,
-- and two consist of a single colored long tile.
example : Nat.card (lucasLeonardoBracelets 2 4) = 13 := by
  rw [Nat.card_congr (splitLast 2 4)]
  norm_num [Nat.card_subtype_true, card_one, card_three]

-- A client can transfer a bracelet count to the recurrence sequence.
example : lucasLeonardoP 2 3 = 10 := by
  rw [← card_lucasLeonardoBracelets 2 3 (by decide) (by decide), card_three]
  rfl
