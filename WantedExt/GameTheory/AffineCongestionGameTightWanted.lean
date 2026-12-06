/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.AffineCongestionGame

namespace MetaMathlibExt

@[expose] public section

open MathlibExt.GameTheory.PotentialGame MathlibExt.GameTheory.NoRegretDynamics

/-- **The price of anarchy `5/2` for affine congestion games is attained.** There is a
three-player atomic congestion game on six resources, with two strategies per player and
identity delays `ℓₑ(k) = k`, having a pure Nash equilibrium whose social cost is exactly `5/2`
times the globally optimal social cost. The optimal cost is positive. Together with
`MathlibExt.GameTheory.AffineCongestionGame.socialCost_le_of_isPureNash_of_affine`, this shows
that the bound for nonnegative affine delays is tight.

Sources: George Christodoulou and Elias Koutsoupias, *The Price of Anarchy of Finite Congestion
Games*, STOC 2005; Baruch Awerbuch, Yossi Azar and Amir Epstein, *The Price of Routing
Unsplittable Flow*, STOC 2005; Tim Roughgarden, *Intrinsic Robustness of the Price of Anarchy*,
Journal of the ACM, 2015. -/
public theorem_wanted exists_isPureNash_socialCost_eq_five_halves_optimum :
    ∃ G : CongestionGame (Fin 3) (Fin 6) (fun _ => Fin 2),
      (∀ (e : Fin 6) (k : ℕ), G.delay e k = (k : ℝ)) ∧
      ∃ s t : Fin 3 → Fin 2,
        IsPureNash G.cost s ∧
        (∀ u : Fin 3 → Fin 2, socialCost G.cost t ≤ socialCost G.cost u) ∧
        0 < socialCost G.cost t ∧
        socialCost G.cost s = (5 / 2 : ℝ) * socialCost G.cost t

end

end MetaMathlibExt
