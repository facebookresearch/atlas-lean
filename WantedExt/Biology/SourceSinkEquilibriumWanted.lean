/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt

/-!
# Source–sink equilibrium in a two-habitat quantitative-trait model

The monomorphic, mutation-free population balances and the source–sink
equilibrium of Mirrahimi and Gandon (2020).
-/

@[expose] public section

namespace WantedExt.Biology.SourceSinkEquilibriumWanted

/-- Nonnegative populations at a mutation-free monomorphic equilibrium with
trait `z`, habitat optima `-θ` and `θ`, quadratic selection, and migration
rates `m₁`, `m₂` out of their respective habitats. These are the population
balances for phenotype measures `Nᵢ • δ_z`. -/
def IsMonomorphicEquilibrium
    (r₁ r₂ s₁ s₂ κ₁ κ₂ θ m₁ m₂ z N₁ N₂ : ℝ) : Prop :=
  0 ≤ N₁ ∧ 0 ≤ N₂ ∧
    N₁ * (r₁ - s₁ * (z + θ) ^ 2 - κ₁ * N₁) + m₂ * N₂ - m₁ * N₁ = 0 ∧
    N₂ * (r₂ - s₂ * (z - θ) ^ 2 - κ₂ * N₂) + m₁ * N₁ - m₂ * N₂ = 0

/-- **Source–sink equilibrium.** With positive competition coefficients,
no mutation, no migration from habitat 2 (`m₂ = 0`), and
`0 < m₁ < r₁`, a monomorphic equilibrium at the source optimum `-θ`
exists with a persistent source. Every such equilibrium with `N₁ > 0`
has source population `(r₁ - m₁) / κ₁` and sink population
`(a + √(a² + 4 m₁ (r₁ - m₁) κ₂ / κ₁)) / (2 κ₂)`, where
`a = r₂ - 4 s₂ θ²`. The square root exceeds `|a|`, and the sink
population is positive even when `a < 0`.

Without immigration (`m₁ = m₂ = 0`), the same plus-root expression
reduces to `max a 0 / κ₂`, and vanishes when `r₂ ≤ 4 s₂ θ²`.
In that case every nonnegative monomorphic equilibrium has zero sink
population, so persistence with negative intrinsic growth requires immigration.
The no-immigration expression selects the plus root; when `a > 0`,
the extinct sink also satisfies the balance equations.

Source: S. Mirrahimi and S. Gandon, "Evolution of specialization in
heterogeneous environments: equilibrium between selection, mutation and
migration", Genetics 214 (2020), Section 2, equations (1)–(5), and the
source–sink scenario of Section 3,
https://doi.org/10.1534/genetics.119.302868. -/
theorem_wanted source_sink_equilibrium
    (r₁ r₂ s₁ s₂ κ₁ κ₂ θ m₁ : ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) :
    let a := r₂ - 4 * s₂ * θ ^ 2
    let D := a ^ 2 + 4 * m₁ * (r₁ - m₁) * κ₂ / κ₁
    (0 < m₁ → m₁ < r₁ →
      (∃ N₁ N₂ : ℝ, 0 < N₁ ∧
        IsMonomorphicEquilibrium r₁ r₂ s₁ s₂ κ₁ κ₂ θ m₁ 0 (-θ) N₁ N₂) ∧
      |a| < Real.sqrt D ∧
      (∀ N₁ N₂ : ℝ,
        IsMonomorphicEquilibrium r₁ r₂ s₁ s₂ κ₁ κ₂ θ m₁ 0 (-θ) N₁ N₂ →
        0 < N₁ →
          N₁ = (r₁ - m₁) / κ₁ ∧
          N₂ = (a + Real.sqrt D) / (2 * κ₂) ∧
          0 < N₂)) ∧
    ((a + Real.sqrt (a ^ 2)) / (2 * κ₂) = max a 0 / κ₂ ∧
      (r₂ ≤ 4 * s₂ * θ ^ 2 →
        (a + Real.sqrt (a ^ 2)) / (2 * κ₂) = 0) ∧
      (∀ N₁ N₂ : ℝ,
        IsMonomorphicEquilibrium r₁ r₂ s₁ s₂ κ₁ κ₂ θ 0 0 (-θ) N₁ N₂ →
        r₂ ≤ 4 * s₂ * θ ^ 2 → N₂ = 0))

end WantedExt.Biology.SourceSinkEquilibriumWanted
