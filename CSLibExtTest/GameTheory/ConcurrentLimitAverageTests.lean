/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.GameTheory.ConcurrentLimitAverage

/-!
# Tests for Nash equilibria of turn-based limit-average games

Two players take turns: player `0` controls state `0` and player `1` controls state `1`, and the
controller chooses whether to stay or to move to the other state. The game is turn-based, so it
has a Nash equilibrium from state `0`.
-/

@[expose] public section

namespace CSLibExtTest.GameTheory.ConcurrentLimitAverage

open Cslib.ConcurrentLimitAverageWanted

/-- The player who controls state `s` is `s`. The controller chooses `true` to move to the other
state; the other player has the single action `false`. Player `i` gets `1` in state `i`. -/
def turns : ConcurrentGame (Fin 2) (Fin 2) Bool where
  actions i s := if i = s then Finset.univ else {false}
  actions_nonempty i s := by split_ifs <;> simp
  trans s a := if a s then 1 - s else s
  reward i s := if i = s then 1 else 0

theorem turns_isTurnBased : IsTurnBased turns := by
  intro s
  refine ⟨s, fun j hj => ?_⟩
  simp [turns, hj]

/-- `turns` has a Nash equilibrium from state `0`. -/
example : ∃ σ : ∀ i : Fin 2, Strategy (Fin 2) (Fin 2) Bool turns i,
    IsNashEquilibrium turns σ 0 :=
  turnBased_hasNashEquilibrium turns 0 turns_isTurnBased

end CSLibExtTest.GameTheory.ConcurrentLimitAverage
