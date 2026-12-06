/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Matching.StrictRankingCount

/-!
# Tests: the number of strict rankings

`card_strictTotalOrder` at zero, one and four alternatives (`0! = 1! = 1`, `4! = 24`), at the
non-`Fin` types `Empty`, `Unit`, `Bool` and `Option (Fin 3)`, and the one-ranking corollary.
Negative controls: the count is not `m ^ 2`, `2 ^ m` or `m.choose 2` at four alternatives.
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExtTest.Algorithms.Lean.Matching.StrictRankingCount

open MathlibExt.Order
open Cslib.Algorithms.Lean.Matching.GaleShapley

example : Nat.card (StrictTotalOrder (Fin 0)) = 1 := by
  rw [card_strictTotalOrder, Fintype.card_fin]
  rfl

example : Nat.card (StrictTotalOrder (Fin 1)) = 1 := by
  rw [card_strictTotalOrder, Fintype.card_fin]
  rfl

example : Nat.card (StrictTotalOrder (Fin 4)) = 24 := by
  rw [card_strictTotalOrder, Fintype.card_fin]
  rfl

example : Nat.card (StrictTotalOrder Empty) = 1 := card_strictTotalOrder_of_card_le_one (by simp)

example : Nat.card (StrictTotalOrder Unit) = 1 := card_strictTotalOrder_of_card_le_one (by simp)

example : Nat.card (StrictTotalOrder Bool) = 2 := by
  rw [card_strictTotalOrder, Fintype.card_bool]
  rfl

example : Nat.card (StrictTotalOrder (Option (Fin 3))) = 24 := by
  rw [card_strictTotalOrder, Fintype.card_option, Fintype.card_fin]
  rfl

/-- Negative controls at four alternatives. -/
example : Nat.card (StrictTotalOrder (Fin 4)) ≠ 4 ^ 2 ∧ Nat.card (StrictTotalOrder (Fin 4)) ≠ 2 ^ 4 ∧
    Nat.card (StrictTotalOrder (Fin 4)) ≠ Nat.choose 4 2 := by
  rw [card_strictTotalOrder, Fintype.card_fin]
  decide

/-- Relabeling along `Fin 2 ≃ Bool` sends the order `0 ≻ 1` to `false ≻ true`. -/
example (r : StrictTotalOrder (Fin 2)) (h : r.lt 0 1) :
    (strictTotalOrderCongr finTwoEquiv r).lt false true := h

end CSLibExtTest.Algorithms.Lean.Matching.StrictRankingCount
