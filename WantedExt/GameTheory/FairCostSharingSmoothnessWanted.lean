/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.FairCostSharingComputations

namespace MetaMathlibExt

open Finset MathlibExt.GameTheory.PotentialGame
  MathlibExt.GameTheory.PotentialGame.FairCostSharing
  MathlibExt.GameTheory.NoRegretDynamics

/-- **Smoothness and sharp price of anarchy of fair cost sharing.** With finite players
and resources and nonnegative resource costs, a fair cost-sharing game is `(k, 0)`-smooth,
where `k` is the number of players. Every pure Nash equilibrium has total cost at most
`k` times that of every comparison profile. With finite strategy types, the same bound
holds for the expected total cost of every exact coarse correlated equilibrium.

For `k > 0` and `ε ≥ 0`, the two parallel links of costs `1 + ε` and `k` have a pure Nash
equilibrium with all players on the second link; every switch is strictly worse if `ε > 0`.
The two consensus profiles cost `k` and `1 + ε`, giving ratio `k / (1 + ε)`. The optimum
is `min (1 + ε) k`, so this is the ratio against the optimum when `1 + ε ≤ k`.
At `ε = 0` the ratio is exactly `k`; for `k > 1`, strict equilibria approach this bound.

Sources: Tim Roughgarden, "Intrinsic Robustness of the Price of Anarchy", Journal of the ACM
62(5) (2015), Definition 2.1 and Theorem 3.2; Éva Tardos and Tom Wexler, "Network Formation
Games and the Potential Function Method", Algorithmic Game Theory (2007), §19.3.1,
Figure 19.3(a); Tim Roughgarden and Éva Tardos, "Introduction to the Inefficiency of
Equilibria", Algorithmic Game Theory (2007), Example 17.2. -/
public theorem_wanted fairCostSharing_smoothness_and_price_of_anarchy
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [Finite R] [DecidableEq R]
    {S : ι → Type*} (G : FairCostSharing ι R S) :
    (let c := G.toCongestionGame.cost
     IsSmooth c (Fintype.card ι) 0 ∧
       (∀ s, IsPureNash c s → ∀ t, socialCost c s ≤ Fintype.card ι * socialCost c t) ∧
       (∀ [∀ i, Fintype (S i)] (σ : (∀ i, S i) → ℝ), IsCoarseCorrelatedEq c σ 0 →
         ∀ t, ∑ s, σ s * socialCost c s ≤ Fintype.card ι * socialCost c t)) ∧
    (∀ (ε : ℝ) (hε : 0 ≤ ε), 0 < Fintype.card ι →
      let c := (parallelLinks ι (1 + ε) (Fintype.card ι)
        (by positivity) (Nat.cast_nonneg _)).toCongestionGame.cost
      let high : ι → Bool := fun _ => true
      let low : ι → Bool := fun _ => false
      IsPureNash c high ∧ (0 < ε → ∀ i, c i high < c i (Function.update high i false)) ∧
        socialCost c high = Fintype.card ι ∧ socialCost c low = 1 + ε ∧
        socialCost c high / socialCost c low = Fintype.card ι / (1 + ε) ∧
        IsLeast (Set.range (socialCost c)) (min (1 + ε) (Fintype.card ι)))

end MetaMathlibExt
