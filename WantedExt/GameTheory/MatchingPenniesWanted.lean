/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.MatchingPennies

@[expose] public section

namespace MathlibExt.GameTheory.Wanted

open Convexity (StdSimplex)
open MixedNashExistence (IsMixedNash)

/-- **Matching pennies has no pure Nash equilibrium.** The two players choose Boolean sides.
Their payoffs are `(1, -1)` when the choices match and `(-1, 1)` when they differ.
Every pure profile admits a strictly profitable unilateral deviation, so none is a pure
Nash equilibrium. The prerequisite `IsPureNash` uses costs, here the negated payoffs.
There is exactly one mixed Nash equilibrium, and a mixed profile is an equilibrium exactly
when each player assigns probability `1 / 2` to each side.

Source: ATLAS roadmap, *Matching pennies has no pure Nash equilibrium*, derived there from
the definitions and linked results; no external source is followed. -/
public theorem_wanted matchingPennies_no_pure_nash_unique_mixed_nash :
    (∀ σ : Fin 2 → Bool, ∃ (i : Fin 2) (t : Bool),
      matchingPennies.payoff i σ < matchingPennies.payoff i (Function.update σ i t)) ∧
    (∀ σ : Fin 2 → Bool, ¬ _root_.IsPureNash matchingPennies.cost σ) ∧
    (∃! σ : Fin 2 → StdSimplex ℝ Bool, IsMixedNash matchingPennies.payoff σ) ∧
    ∀ σ : Fin 2 → StdSimplex ℝ Bool,
      IsMixedNash matchingPennies.payoff σ ↔ ∀ (i : Fin 2) (b : Bool), (σ i).weights b = 1 / 2

end MathlibExt.GameTheory.Wanted
