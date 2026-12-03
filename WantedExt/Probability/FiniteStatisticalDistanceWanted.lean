/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.FiniteStatisticalDistance

set_option autoImplicit false

public section

open scoped BigOperators
open MathlibExt.Probability.MarkovMixing (tvDist)
open MathlibExt.Probability.FiniteStatisticalDistance (productMass sharedMass mixtureMass)

namespace WantedExt.Probability.FiniteStatisticalDistanceWanted

/-- **Statistical distance of products and with shared public samples.** For finite probability
vectors the distance between independent product laws is at most the sum of the coordinate
distances; for `k` independent copies it is at most `k` times the one-copy distance. For products
conditional on a common revealed sample, the bound is the sample-weighted sum of the coordinate
distances. More generally, revealing that sample makes the distance exactly the expected
conditional distance, whose square is bounded by the expected square. Hiding a mixture's index
bounds its distance to a fixed law by the average distance from the components. An absolutely
`B`-bounded score changes its expectation by at most `2 * B` times the distance, and the sum of
the pointwise minimum masses is one minus the distance. In the proved library,
`abs_score_difference_le` also applies to arbitrary real weights, and `sum_min_eq_one_sub_tvDist`
also applies to signed weights of total mass one. -/
theorem_wanted finiteStatisticalDistance_productsAndSharedSamples
    {ι σ α : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype α]
    [∀ i, Fintype (A i)] :
    (∀ (p q : (i : ι) → A i → ℝ),
      (∀ i a, 0 ≤ p i a) → (∀ i, (∑ a, p i a) = 1) →
      (∀ i a, 0 ≤ q i a) → (∀ i, (∑ a, q i a) = 1) →
      tvDist (productMass p) (productMass q) ≤ ∑ i, tvDist (p i) (q i)) ∧
    (∀ (k : ℕ) (p q : α → ℝ),
      (∀ a, 0 ≤ p a) → (∑ a, p a) = 1 → (∀ a, 0 ≤ q a) → (∑ a, q a) = 1 →
      tvDist (productMass (fun _ : Fin k => p)) (productMass (fun _ : Fin k => q)) ≤
        (k : ℝ) * tvDist p q) ∧
    (∀ (π : σ → ℝ) (P Q : σ → (i : ι) → A i → ℝ),
      (∀ s, 0 ≤ π s) → (∑ s, π s) = 1 →
      (∀ s i a, 0 ≤ P s i a) → (∀ s i, (∑ a, P s i a) = 1) →
      (∀ s i a, 0 ≤ Q s i a) → (∀ s i, (∑ a, Q s i a) = 1) →
      tvDist (sharedMass π fun s => productMass (P s))
          (sharedMass π fun s => productMass (Q s)) ≤
        ∑ s, π s * ∑ i, tvDist (P s i) (Q s i)) ∧
    (∀ (π : σ → ℝ) (K L : σ → α → ℝ),
      (∀ s, 0 ≤ π s) → (∑ s, π s) = 1 →
      (∀ s a, 0 ≤ K s a) → (∀ s, (∑ a, K s a) = 1) →
      (∀ s a, 0 ≤ L s a) → (∀ s, (∑ a, L s a) = 1) →
      tvDist (sharedMass π K) (sharedMass π L) = ∑ s, π s * tvDist (K s) (L s) ∧
      tvDist (sharedMass π K) (sharedMass π L) ^ 2 ≤ ∑ s, π s * tvDist (K s) (L s) ^ 2) ∧
    (∀ (π : σ → ℝ) (K : σ → α → ℝ) (q : α → ℝ),
      (∀ s, 0 ≤ π s) → (∑ s, π s) = 1 →
      (∀ s a, 0 ≤ K s a) → (∀ s, (∑ a, K s a) = 1) → (∀ a, 0 ≤ q a) → (∑ a, q a) = 1 →
      tvDist (mixtureMass π K) q ≤ ∑ s, π s * tvDist (K s) q) ∧
    (∀ (p q g : α → ℝ) (B : ℝ),
      (∀ a, 0 ≤ p a) → (∑ a, p a) = 1 → (∀ a, 0 ≤ q a) → (∑ a, q a) = 1 →
      (∀ a, |g a| ≤ B) →
      |(∑ a, p a * g a) - ∑ a, q a * g a| ≤ 2 * B * tvDist p q) ∧
    (∀ (p q : α → ℝ),
      (∀ a, 0 ≤ p a) → (∑ a, p a) = 1 → (∀ a, 0 ≤ q a) → (∑ a, q a) = 1 →
      (∑ a, min (p a) (q a)) = 1 - tvDist p q)

end WantedExt.Probability.FiniteStatisticalDistanceWanted
