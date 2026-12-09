/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.PotentialGame
public import MathlibExt.GameTheory.PotentialTypes
public import Mathlib.Logic.Relation

@[expose] public section

namespace MathlibExt.GameTheory.PotentialGame

/-- **Finite improvement property from generalized ordinal potentials.** For a game with
costs `cost`, no infinite sequence of strictly improving unilateral moves exists if and
only if the improving-move relation is well founded. If there are finitely many strategy
profiles and the game has a generalized ordinal potential, then it has the finite
improvement property. If there are finitely many strategy profiles and the game has the
finite improvement property, then it has a pure Nash equilibrium reachable from every
profile: from each starting profile, some pure Nash equilibrium can be reached in zero
or more strictly improving unilateral moves. A weighted potential with all weights
positive is an ordinal potential (positivity of the weights is part of
`IsWeightedPotential`).

Finiteness is the page's hypothesis for the potential-to-FIP and FIP-to-Nash claims;
the FIP characterization and the weighted-to-ordinal claim need no finiteness.

Source: Dov Monderer and Lloyd S. Shapley, "Potential Games", Games and Economic Behavior
14 (1996), 124–143, §2, doi:10.1006/game.1996.0044. -/
public theorem_wanted mondererShapley_finiteImprovement
    {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    (cost : ι → (∀ i, S i) → ℝ) :
    ((¬ ∃ f : ℕ → (∀ i, S i), ∀ n, ImprovingMove cost (f (n + 1)) (f n)) ↔
      WellFounded (ImprovingMove cost)) ∧
    (∀ [Finite (∀ i, S i)] (Φ : (∀ i, S i) → ℝ),
      IsGeneralizedOrdinalPotential cost Φ → WellFounded (ImprovingMove cost)) ∧
    (∀ [Finite (∀ i, S i)],
      WellFounded (ImprovingMove cost) →
        ∀ s, ∃ t, IsPureNash cost t ∧ Relation.ReflTransGen (ImprovingMove cost) t s) ∧
    (∀ (Φ : (∀ i, S i) → ℝ) (w : ι → ℝ),
      IsWeightedPotential cost Φ w → IsOrdinalPotential cost Φ)

end MathlibExt.GameTheory.PotentialGame
