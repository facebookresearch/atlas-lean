/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.IncrementAuction
import Mathlib.Tactic

/-!
**Repeated displacement, an unsold alternative, and a final overbid.**
With two buyers and the textbook increment, all of the first four bids can target item
zero; the fifth buys item one and the resulting crossed assignment beats the diagonal. In
a one-item zero-value market the only item is affordable before the bid, but not after it.
The latter is compatible with approximate demand and exact welfare optimality.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 17.4.1, pp. 305–306, gives the auction and
its end-price estimate. The concrete traces and boundary checks below are supplied here. -/

namespace MathlibExtTest.GameTheory.Matching.IncrementAuction

open MathlibExt.GameTheory.Matching.IncrementAuction Finset

private def V (i j : Bool) : ℝ := if j then (if i then 0 else 1) else 2
private noncomputable abbrev d := (1 / 3 : ℝ)
private abbrev s₀ := (initial : State Bool)
private abbrev s₁ := bid s₀ false false
private abbrev s₂ := bid s₁ true false
private abbrev s₃ := bid s₂ true false
private abbrev s₄ := bid s₃ true false
private abbrev s₅ := bid s₄ true true

private theorem trace : Bids V d 5 s₀ s₅ := by
  refine .cons ⟨false, false, rfl, ?_, rfl⟩ (.cons ⟨true, false, rfl, ?_, rfl⟩
    (.cons ⟨true, false, rfl, ?_, rfl⟩ (.cons ⟨true, false, rfl, ?_, rfl⟩
      (.cons ⟨true, true, rfl, ?_, rfl⟩ (.nil _)))))
  all_goals
    constructor
    · norm_num [s₀, s₁, s₂, s₃, s₄, bid, initial, price, V, d]
    · intro j; cases j <;> norm_num [s₀, s₁, s₂, s₃, s₄, bid, initial, price, V, d]

example : Bids V d 5 initial s₅ ∧ Finished s₅ ∧ winner s₂ false = some true ∧
    winner s₂ true = none ∧ price d s₅ false = 4 / 3 ∧ price d s₅ true = 1 / 3 ∧
    (∑ i, V i (s₅.holder.symm i)) = 3 ∧ (∑ i, V i i) = 2 := by
  refine ⟨trace, by intro j; cases j <;> decide, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [s₀, s₁, s₂, s₃, s₄, s₅, bid, initial, price, d, V, Fintype.sum_bool]

example : let W := fun _ _ : Unit => (0 : ℝ)
    let s := bid (initial : State Unit) () ()
    Bids W (1 / 2) 1 initial s ∧ Finished s ∧ ¬ Demands W (1 / 2) s () () := by
  intro W s
  refine ⟨.cons ⟨(), (), rfl, ⟨by norm_num [price, W, initial], fun _ => le_rfl⟩, rfl⟩ (.nil _),
    fun j => by cases j; decide, fun h => ?_⟩
  have no := h.1; norm_num [W, price, s, bid, initial] at no

-- Nonnegativity is needed for progress: a lone negative value cannot support the first bid.
example : let W := fun _ _ : Unit => (-1 : ℝ)
    ¬ Finished (initial : State Unit) ∧ ¬ ∃ s, Step W (1 / 2) initial s := by
  intro W; refine ⟨fun h => (Nat.lt_irrefl 0) (h ()), ?_⟩
  rintro ⟨s, a, b, _, h, _⟩; have afford := h.1
  norm_num [W, price, initial] at afford

example : Finished (initial : State (Fin 0)) := fun j => j.elim0

end MathlibExtTest.GameTheory.Matching.IncrementAuction
