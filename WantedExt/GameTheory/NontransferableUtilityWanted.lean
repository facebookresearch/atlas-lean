/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.NontransferableUtility

@[expose] public section

namespace MathlibExt.GameTheory.NontransferableUtilityWanted

open MathlibExt.GameTheory
open MathlibExt.GameTheory.ApproximateCore

/-- **Nontransferable-utility cooperative game, core, and balancedness.**
On a finite player type, any family `V` of feasible utility sets whose membership depends only
on coalition members' coordinates defines an `NTUGame`. Its core consists exactly of
grand-coalition feasible allocations that no nonempty coalition can strictly improve for every
member. The game is balanced exactly when feasibility for every coalition in any balanced
collection implies grand-coalition feasibility.

Finiteness is the n-person setting of the sources. Coalitions are represented by `Finset`;
balanced collections exclude the empty coalition and have nonnegative weights with total
coverage one at every player, expressed by the existing `IsBalancedWeights`. Feasibility is
required for every coalition in the collection, including any with zero weight.

Sources: Herbert E. Scarf, "The Core of an N Person Game", Econometrica 35(1) (1967), pp. 50–69,
definitions on pp. 50–51 and immediately before Theorem 1; Lloyd S. Shapley, "On Balanced Games
Without Side Payments", in Mathematical Programming, Academic Press (1973), pp. 261–290,
§§2–3. -/
theorem_wanted nontransferableUtility_specification
    {Player : Type*} [Fintype Player] [DecidableEq Player]
    (V : Finset Player → Set (Player → ℝ))
    (hCylinder : ∀ (S : Finset Player) (x y : Player → ℝ),
      (∀ i ∈ S, x i = y i) → (x ∈ V S ↔ y ∈ V S)) :
    ∃ G : NTUGame Player,
      G.feasible = V ∧
      (∀ x : Player → ℝ,
        x ∈ G.core ↔ x ∈ V Finset.univ ∧
          ¬ ∃ S : Finset Player, S.Nonempty ∧
            ∃ y ∈ V S, ∀ i ∈ S, x i < y i) ∧
      (G.IsBalanced ↔
        ∀ (B : Finset (Finset Player)) (w : Finset Player → ℝ),
          ∅ ∉ B →
          IsBalancedWeights (fun S => if S ∈ B then w S else 0) →
          ∀ x : Player → ℝ, (∀ S ∈ B, x ∈ V S) → x ∈ V Finset.univ)

end MathlibExt.GameTheory.NontransferableUtilityWanted
