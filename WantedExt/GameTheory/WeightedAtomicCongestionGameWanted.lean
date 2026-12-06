/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.NNReal.Basic
public import MathlibExt.GameTheory.PotentialGame

@[expose] public section

namespace MathlibExt.GameTheory.WeightedAtomicCongestionGameWanted

open Finset
open scoped NNReal

/-- **Weighted atomic congestion game.** For nonnegative player weights and real-valued
latencies on nonnegative loads, construct the resource load, weight-scaled player cost,
and social cost using the resource selections of `CongestionGame`. Unit weights recover
ordinary loads; when latencies agree with ordinary delays at natural loads, they also
recover ordinary player costs and their sum as social cost.

We use the standard finite-player, finite-resource model with finite nonempty strategy
sets. Zero weights are allowed, and no positivity or monotonicity of latency is imposed.

Sources: Noam Nisan, Tim Roughgarden, Eva Tardos and Vijay V. Vazirani (eds.),
*Algorithmic Game Theory*, Cambridge University Press, 2007; Baruch Awerbuch, Yossi Azar
and Amir Epstein, *The Price of Routing Unsplittable Flow*, STOC, 2005. -/
def_wanted weightedAtomicCongestionGame
    {ι R : Type*} [Fintype ι] [Fintype R] [DecidableEq R]
    {S : ι → Type*} [∀ i, Finite (S i)] [∀ i, Nonempty (S i)]
    (G : MathlibExt.GameTheory.PotentialGame.CongestionGame ι R S)
    (w : ι → ℝ≥0) (latency : R → ℝ≥0 → ℝ) :
    Σ load : (∀ i, S i) → R → ℝ≥0,
      Σ cost : ι → (∀ i, S i) → ℝ,
        { socialCost : (∀ i, S i) → ℝ //
          (∀ s e, load s e = ∑ i with e ∈ G.uses i (s i), w i) ∧
          (∀ i s, cost i s = (w i : ℝ) *
            ∑ e ∈ G.uses i (s i), latency e (load s e)) ∧
          (∀ s, socialCost s = ∑ e, (load s e : ℝ) * latency e (load s e)) ∧
          ((∀ i, w i = 1) →
            (∀ s e, load s e = (G.load s e : ℝ≥0)) ∧
            ((∀ e (n : ℕ), latency e n = G.delay e n) →
              (∀ i s, cost i s = G.cost i s) ∧
              ∀ s, socialCost s = ∑ i, G.cost i s)) }

end MathlibExt.GameTheory.WeightedAtomicCongestionGameWanted
