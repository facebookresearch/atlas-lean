/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.BayesianCostGame

public section

open scoped BigOperators

namespace MathlibExt.GameTheory.BayesianSmoothnessWanted

/-- **Smoothness extends to pure Bayes–Nash equilibria with independent types.**
For finitely many players with independent finite types and fixed action sets, let `cStar`
minimize ex-post social cost at every type profile. If `lam > 0`, `mu < 1`, and the smoothness
inequality holds for every pair of type profiles `θ`, `φ` and every action profile `a`, then
every pure Bayes–Nash equilibrium has expected social cost at most `lam / (1 - mu)` times
the expected optimum. Expectations use the product prior `G.jointPrior`; the optimum at `θ`
is `G.socialCost θ (cStar θ)`.

Sources: Tim Roughgarden, *The Price of Anarchy in Games of Incomplete Information*,
Proceedings of EC 2012; Vasilis Syrgkanis and Éva Tardos, *Composable and Efficient Mechanisms*,
Proceedings of STOC 2013. -/
theorem_wanted expected_socialCost_le_of_smooth
    {ι : Type*} {Θ S : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Θ i)] (G : IndependentBayesianCostGame ι Θ S)
    (cStar : (∀ i, Θ i) → ∀ i, S i)
    (hopt : ∀ (θ : ∀ i, Θ i) (a : ∀ i, S i),
      G.socialCost θ (cStar θ) ≤ G.socialCost θ a)
    (lam mu : ℝ) (hlam : 0 < lam) (hmu : mu < 1)
    (hsmooth : ∀ (θ φ : ∀ i, Θ i) (a : ∀ i, S i),
      (∑ i, G.cost i (θ i) (Function.update a i (cStar θ i))) ≤
        lam * G.socialCost θ (cStar θ) + mu * G.socialCost φ a)
    (σ : ∀ i, Θ i → S i) (hσ : G.IsPureBayesNash σ) :
    (∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (fun i ↦ σ i (θ i))) ≤
      lam / (1 - mu) * ∑ θ, (G.jointPrior θ).toReal * G.socialCost θ (cStar θ)

end MathlibExt.GameTheory.BayesianSmoothnessWanted
