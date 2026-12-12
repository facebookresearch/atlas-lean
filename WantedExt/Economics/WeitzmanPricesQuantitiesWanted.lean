/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Wanted: Weitzman's prices versus quantities

The comparative advantage of prices over quantities in Weitzman's quadratic model.
-/

@[expose] public section

namespace WantedExt.Economics.WeitzmanPricesQuantitiesWanted

open MeasureTheory

/-- Weitzman's quadratic regulation model:
`B(q) = b₀ + (b₁ + β)(q - q̂) - (b₂/2)(q - q̂)²` and
`C(q) = a₀ + (c₁ + α)(q - q̂) + (c₂/2)(q - q̂)²`, with random `α, β, a₀, b₀`
(Weitzman 1974, https://doi.org/10.2307/2296698). -/
structure QuadraticModel (Ω : Type*) where
  /-- The reference quantity `q̂`. -/
  qhat : ℝ
  /-- Expected marginal benefit `b₁` at `q̂`. -/
  b₁ : ℝ
  /-- Expected marginal cost `c₁` at `q̂`. -/
  c₁ : ℝ
  /-- Benefit curvature `b₂`. -/
  b₂ : ℝ
  /-- Cost curvature `c₂`. -/
  c₂ : ℝ
  /-- Marginal-cost shock `α`. -/
  α : Ω → ℝ
  /-- Marginal-benefit shock `β`. -/
  β : Ω → ℝ
  /-- Cost intercept `a₀`. -/
  a₀ : Ω → ℝ
  /-- Benefit intercept `b₀`. -/
  b₀ : Ω → ℝ

namespace QuadraticModel

variable {Ω : Type*}

/-- Realized benefit `B(q, θ) = b₀ + (b₁ + β)(q - q̂) - (b₂/2)(q - q̂)²`
(Weitzman 1974, https://doi.org/10.2307/2296698). -/
noncomputable def benefit (M : QuadraticModel Ω) (ω : Ω) (q : ℝ) : ℝ :=
  M.b₀ ω + (M.b₁ + M.β ω) * (q - M.qhat) - M.b₂ / 2 * (q - M.qhat) ^ 2

/-- Realized cost `C(q, η) = a₀ + (c₁ + α)(q - q̂) + (c₂/2)(q - q̂)²`
(Weitzman 1974, https://doi.org/10.2307/2296698). -/
noncomputable def cost (M : QuadraticModel Ω) (ω : Ω) (q : ℝ) : ℝ :=
  M.a₀ ω + (M.c₁ + M.α ω) * (q - M.qhat) + M.c₂ / 2 * (q - M.qhat) ^ 2

/-- Firms' response to the price `p`: `h(p, η) = q̂ + (p - c₁ - α) / c₂`, where marginal
cost equals `p` (Weitzman 1974, https://doi.org/10.2307/2296698). -/
noncomputable def firmQuantity (M : QuadraticModel Ω) (p : ℝ) (ω : Ω) : ℝ :=
  M.qhat + (p - M.c₁ - M.α ω) / M.c₂

/-- Expected net benefit `E[B(q) - C(q)]` of the quantity instrument `q`
(Weitzman 1974, https://doi.org/10.2307/2296698). -/
noncomputable def quantityValue [MeasurableSpace Ω] (M : QuadraticModel Ω) (P : Measure Ω)
    (q : ℝ) : ℝ :=
  ∫ ω, (M.benefit ω q - M.cost ω q) ∂P

/-- Expected net benefit `E[B(h(p)) - C(h(p))]` of the price instrument `p`
(Weitzman 1974, https://doi.org/10.2307/2296698). -/
noncomputable def priceValue [MeasurableSpace Ω] (M : QuadraticModel Ω) (P : Measure Ω)
    (p : ℝ) : ℝ :=
  ∫ ω, (M.benefit ω (M.firmQuantity p ω) - M.cost ω (M.firmQuantity p ω)) ∂P

end QuadraticModel

/-- **Weitzman's prices versus quantities theorem.** In the quadratic model with
`b₂, c₂ > 0`, `b₁ = c₁`, square-integrable shocks and intercepts with `E α = E β = 0` and
`σ² = E[α²]`: the firm's quantity maximizes profit `p q - C(q)`; the optimal quantity is
`q̂` and the optimal price is `c₁`; the comparative advantage of prices is
`Δ = σ² (c₂ - b₂) / (2 c₂²) - E[α β] / c₂`; and if `E[α β] = 0` and `σ² > 0`, prices are
strictly better iff `c₂ > b₂`, and equally good when `c₂ = b₂`.

Source: M. L. Weitzman, The Review of Economic Studies 41(4) (1974), 477–491,
https://doi.org/10.2307/2296698. -/
public theorem_wanted weitzman_prices_vs_quantities
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : QuadraticModel Ω) (hb₂ : 0 < M.b₂) (hc₂ : 0 < M.c₂) (hb₁c₁ : M.b₁ = M.c₁)
    (hα : MemLp M.α 2 P) (hβ : MemLp M.β 2 P) (ha₀ : MemLp M.a₀ 2 P) (hb₀ : MemLp M.b₀ 2 P)
    (hEα : ∫ ω, M.α ω ∂P = 0) (hEβ : ∫ ω, M.β ω ∂P = 0) :
    (∀ p q ω, p * q - M.cost ω q ≤
      p * M.firmQuantity p ω - M.cost ω (M.firmQuantity p ω)) ∧
    (∀ q, M.quantityValue P q ≤ M.quantityValue P M.qhat) ∧
    (∀ p, M.priceValue P p ≤ M.priceValue P M.c₁) ∧
    M.priceValue P M.c₁ - M.quantityValue P M.qhat =
      (∫ ω, M.α ω ^ 2 ∂P) * (M.c₂ - M.b₂) / (2 * M.c₂ ^ 2) -
        (∫ ω, M.α ω * M.β ω ∂P) / M.c₂ ∧
    ((∫ ω, M.α ω * M.β ω ∂P) = 0 → 0 < ∫ ω, M.α ω ^ 2 ∂P →
      (M.quantityValue P M.qhat < M.priceValue P M.c₁ ↔ M.b₂ < M.c₂) ∧
      (M.b₂ = M.c₂ → M.priceValue P M.c₁ = M.quantityValue P M.qhat))

end WantedExt.Economics.WeitzmanPricesQuantitiesWanted
