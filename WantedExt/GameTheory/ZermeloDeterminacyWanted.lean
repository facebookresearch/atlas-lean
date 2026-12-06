/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.BackwardInduction

/-! # Zermelo determinacy of finite two-person win-lose games -/

@[expose] public section

namespace MathlibExt.GameTheory.PerfectInfoGame

/-- Every leaf pays `1` to its unique winner and `0` to the other player, and
successive decision nodes have different movers. At the root, `previous = none`
allows either player to move first and permits a terminal root. -/
def IsAlternatingWinLoseTree (previous : Option (Fin 2))
    (t : PerfectInfoGame (Fin 2)) : Prop :=
  match t with
  | .leaf payoff =>
      ∃ winner : Fin 2, ∀ i : Fin 2, payoff i = if i = winner then 1 else 0
  | .node mover child =>
      previous ≠ some mover ∧ ∀ k, IsAlternatingWinLoseTree (some mover) (child k)

/-- **Zermelo determinacy.** In a finite two-person perfect-information game with
alternating moves and exactly one winner at every leaf, one player has a pure
strategy guaranteeing victory whatever the opponent does. The finite tree and
nonempty action sets are supplied by `PerfectInfoGame`. The profile `τ` fixes the
winner's choices at every node, including off-path nodes; deviations by the other
player range over all opponent choices while preserving those fixed choices.

Sources: Anna R. Karlin and Yuval Peres, *Game Theory, Alive*, American Mathematical
Society, 2017, Definition 1.0.2 and Theorem 1.2.2 (the finite-tree case).
Bernhard von Stengel, "Equilibrium Computation for Two-Player Games in Strategic
and Extensive Form", in *Algorithmic Game Theory*, Cambridge University Press, 2007. -/
theorem_wanted exists_winning_strategy_of_alternating_win_lose
    (t : PerfectInfoGame (Fin 2)) (h : IsAlternatingWinLoseTree none t) :
    ∃ (winner : Fin 2) (τ : Profile t),
      ∀ (opponent : Fin 2) (τ' : Profile t),
        opponent ≠ winner → Profile.Deviation opponent τ τ' → τ'.outcome winner = 1

end MathlibExt.GameTheory.PerfectInfoGame
