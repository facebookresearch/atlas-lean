/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.NoRegretDynamics
public import MathlibExt.GameTheory.PotentialGame

@[expose] public section

namespace MathlibExt.GameTheory.PolynomialCongestionGame

open Finset MathlibExt.GameTheory.PotentialGame MathlibExt.GameTheory.NoRegretDynamics

/-- **Smoothness and price of anarchy of polynomial congestion games.** For every degree
`d ≥ 1`, there is a unique `φ > 1` with `φ^(d+1) = (1+φ)^d`. There are coefficients
`λ > 0` and `μ ∈ [0,1)`, depending only on `d` and its root, with
`λ / (1-μ) = φ^(d+1)`, for which every unweighted atomic congestion game with finitely
many players and resources and nonnegative latency coefficients of degree at most `d`
is `(λ,μ)`-smooth. Every pure Nash equilibrium, and the expected cost of every exact
coarse correlated equilibrium, costs at most `φ^(d+1)` times every comparison profile,
and hence at most `(d+1)^(d+1)` times it. The expectation uses finite strategy types;
no existence of an equilibrium or an optimal profile is assumed.

Sources: Baruch Awerbuch, Yossi Azar and Amir Epstein, *The Price of Routing Unsplittable
Flow*, STOC 2005; Sebastian Aland et al., *Exact Price of Anarchy for Polynomial Congestion
Games*, STACS 2006; Tim Roughgarden, *Intrinsic Robustness of the Price of Anarchy*,
J. ACM 62(5) (2015), Definition 2.1 and Theorem 3.2. -/
theorem_wanted exists_smoothCoefficients_priceOfAnarchy_of_polynomial (d : ℕ) (hd : 0 < d) :
    (∃! φ : ℝ, 1 < φ ∧ φ ^ (d + 1) = (1 + φ) ^ d) ∧
      ∀ (φ : ℝ), 1 < φ → φ ^ (d + 1) = (1 + φ) ^ d →
        φ ^ (d + 1) ≤ ((d : ℝ) + 1) ^ (d + 1) ∧
          ∃ lam mu : ℝ, 0 < lam ∧ mu ∈ Set.Ico 0 1 ∧
            lam / (1 - mu) = φ ^ (d + 1) ∧
            ∀ (ι R : Type*) [Fintype ι] [DecidableEq ι] [Finite R] [DecidableEq R]
                (S : ι → Type*) (G : CongestionGame ι R S)
                (a : R → Fin (d + 1) → ℝ),
              (∀ e j, 0 ≤ a e j) →
              (∀ e n, G.delay e n = ∑ j, a e j * (n : ℝ) ^ j.val) →
              IsSmooth G.cost lam mu ∧
                (∀ (s : ∀ i, S i), IsPureNash G.cost s → ∀ (t : ∀ i, S i),
                  socialCost G.cost s ≤ φ ^ (d + 1) * socialCost G.cost t ∧
                    socialCost G.cost s ≤ ((d : ℝ) + 1) ^ (d + 1) * socialCost G.cost t) ∧
                (∀ [∀ i, Fintype (S i)] (σ : (∀ i, S i) → ℝ),
                  IsCoarseCorrelatedEq G.cost σ 0 → ∀ (t : ∀ i, S i),
                  (∑ s, σ s * socialCost G.cost s) ≤ φ ^ (d + 1) * socialCost G.cost t ∧
                    (∑ s, σ s * socialCost G.cost s) ≤
                      ((d : ℝ) + 1) ^ (d + 1) * socialCost G.cost t)

end MathlibExt.GameTheory.PolynomialCongestionGame
