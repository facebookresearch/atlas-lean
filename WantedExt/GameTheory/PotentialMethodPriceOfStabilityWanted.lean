/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.PotentialGame
public import MathlibExt.GameTheory.PriceOfAnarchy

@[expose] public section

namespace MathlibExt.GameTheory.PotentialGame

open MathlibExt.GameTheory.NoRegretDynamics (socialCost)
open MathlibExt.GameTheory.PriceOfAnarchy (optCost pureNashEquilibria IsPriceOfStability)

/-- **The potential function method bounds the price of stability.** In a finite cost game
with nonempty strategy sets, let `C = socialCost cost` and let `Φ` be an exact potential.
If `A, B > 0` and `C(t) / A ≤ Φ(t) ≤ B * C(t)` for every profile `t`, then every global
minimizer `s` of `Φ` is a pure Nash equilibrium and satisfies `C(s) ≤ (A * B) * C(t)` for
every profile `t`. If the optimal social cost is positive, the pure Nash price of stability
exists and is at most `A * B`. Nonempty strategy sets ensure a potential minimizer exists;
positive optimal cost is required by `IsPriceOfStability` only for the price refinement.

Source: Eva Tardos and Tom Wexler, "Network Formation Games and the Potential Function
Method", in *Algorithmic Game Theory*, Cambridge University Press, 2007, Theorem 19.13
and its proof. -/
public theorem_wanted isPureNash_and_priceOfStability_le_of_potential_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]
    (cost : ι → (∀ i, S i) → ℝ) (Φ : (∀ i, S i) → ℝ) (A B : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hΦ : IsExactPotential cost Φ)
    (hlower : ∀ t, socialCost cost t / A ≤ Φ t)
    (hupper : ∀ t, Φ t ≤ B * socialCost cost t) :
    (∀ s, (∀ t, Φ s ≤ Φ t) →
      IsPureNash cost s ∧ ∀ t, socialCost cost s ≤ (A * B) * socialCost cost t) ∧
    (0 < optCost cost →
      ∃ ρ : ℝ, IsPriceOfStability cost (pureNashEquilibria cost) ρ ∧ ρ ≤ A * B)

end MathlibExt.GameTheory.PotentialGame
