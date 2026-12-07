/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BackwardInductionNormalForm

/-!
# Payoff computations for perfect-information trees

For a finite perfect-information tree with a player type with decidable equality, these
lemmas compute payoffs in the induced normal form at a terminal node and along the
root action of a tree profile.
-/

public section

namespace MathlibExt.GameTheory.PerfectInfoGame

/-- **Payoff at a terminal node.** For a player type with decidable equality,
every pure strategy profile on a one-leaf tree gives player `i` the leaf payoff `payoff i`. -/
theorem inducedGame_payoff_leaf {ι : Type*} [DecidableEq ι] (payoff : ι → ℝ)
    (σ : ∀ j, Strategy (.leaf payoff) j) (i : ι) :
    (inducedGame (.leaf payoff)).payoff i σ = payoff i := by
  rfl

/-- **Payoff after the root action.** For a player type with decidable equality, when each
player uses their restriction of the pure profile `Profile.node mover child a sub`, player
`i`'s induced-game payoff is their payoff in the child tree `child a` when each player uses
their restriction of `sub a`. There are `n + 1` available root actions. -/
theorem inducedGame_payoff_restrict_node {ι : Type*} [DecidableEq ι] (mover : ι) {n : ℕ}
    (child : Fin (n + 1) → PerfectInfoGame ι) (a : Fin (n + 1))
    (sub : ∀ k, Profile (child k)) (i : ι) :
    (inducedGame (.node mover child)).payoff i (fun j => restrict (.node mover child a sub) j) =
      (inducedGame (child a)).payoff i (fun j => restrict (sub a) j) := by
  change (assemble (fun j => restrict (.node mover child a sub) j)).outcome i =
    (assemble (fun j => restrict (sub a) j)).outcome i
  rw [assemble_restrict, assemble_restrict]
  rfl

end MathlibExt.GameTheory.PerfectInfoGame
