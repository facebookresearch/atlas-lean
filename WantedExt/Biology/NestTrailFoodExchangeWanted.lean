/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace WantedExt.Biology.NestTrailFoodExchangeWanted

open Filter Topology

/-- Receiver and supplier fractions `(R, S)` in the closed unit square. -/
def square : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- The constant-rate nest–trail food-exchange vector field, sending `(R, S)` to
`(α(1 - R) - β(M/N)RS, γ(1 - S) - β(N/M)RS)`. -/
noncomputable def field (α β γ M N : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (α * (1 - x.1) - β * (M / N) * x.1 * x.2,
    γ * (1 - x.2) - β * (N / M) * x.1 * x.2)

/-- The point `(R*, S*)` with `S* = (A - B - 1 + √((A - B - 1)² + 4AB)) / (2A)` and
`R* = B(1 - S*)/S*`, where `A = γM²/(αN²)` and `B = γM/(βN)`. -/
noncomputable def equilibrium (α β γ M N : ℝ) : ℝ × ℝ :=
  let A := γ * M ^ 2 / (α * N ^ 2)
  let B := γ * M / (β * N)
  let S := (A - B - 1 + Real.sqrt ((A - B - 1) ^ 2 + 4 * A * B)) / (2 * A)
  (B * (1 - S) / S, S)

/-- **Global attraction in the nest–trail food-exchange model.** For positive constant rates
`α`, `β`, `γ` and positive trail and nest populations `M`, `N`, the closed square `[0,1]²` is
positively invariant. The displayed point is its unique equilibrium, every initial point in
the square has a solution for all forward time, and every such solution converges to that
equilibrium. A forward solution with a positive period is identically the equilibrium for
nonnegative times, so constant-rate exchange has no nonconstant periodic motion.

Population sizes are represented by positive real numbers, including positive integer counts
via coercion; positivity makes both population ratios well-defined. Integral curves use
one-sided derivatives at the endpoints of their time intervals. The complementary fractions
are `I = 1 - R` and `F = 1 - S`. Pheromone feedback modulating `γ` in the source's
four-dimensional extension is explanatory context.

Source: A. Valentine, D. M. Gordon and A. Bizyaeva, "Mixed-feedback oscillations in the foraging
dynamics of arboreal turtle ants", 2025 IEEE 64th Conference on Decision and Control (CDC),
3806–3811, Section 2 and Theorems 3.1, 4.1–4.2, doi:10.1109/cdc57313.2025.11312995
(arXiv:2504.11551). -/
theorem_wanted global_stability (α β γ M N : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hM : 0 < M) (hN : 0 < N) :
    let f := field α β γ M N
    let e := equilibrium α β γ M N
    (e ∈ square ∧ f e = 0) ∧
      (∀ x ∈ square, f x = 0 → x = e) ∧
      (∀ x₀ ∈ square, ∃ z : ℝ → ℝ × ℝ,
        z 0 = x₀ ∧ IsIntegralCurveOn z (fun _ => f) (Set.Ici 0)) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ z : ℝ → ℝ × ℝ,
        IsIntegralCurveOn z (fun _ => f) (Set.Icc 0 T) → z 0 ∈ square →
          ∀ t ∈ Set.Icc 0 T, z t ∈ square) ∧
      (∀ z : ℝ → ℝ × ℝ, IsIntegralCurveOn z (fun _ => f) (Set.Ici 0) → z 0 ∈ square →
        Tendsto z atTop (𝓝 e) ∧
          ∀ T : ℝ, 0 < T → (∀ t : ℝ, 0 ≤ t → z (t + T) = z t) →
            ∀ t : ℝ, 0 ≤ t → z t = e)

end WantedExt.Biology.NestTrailFoodExchangeWanted
