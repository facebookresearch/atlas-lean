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

set_option autoImplicit false

namespace WantedExt.Economics.WeitzmanPricesQuantitiesWanted

open MeasureTheory

-- Weitzman's quadratic regulation model: reference quantity qhat, expected marginal benefit
-- b₁ and marginal cost c₁ at qhat, curvatures b₂ and c₂, marginal-cost shock α,
-- marginal-benefit shock β, cost intercept a₀ and benefit intercept b₀.
private structure QuadraticModel (Ω : Type*) where
  qhat : ℝ
  b₁ : ℝ
  c₁ : ℝ
  b₂ : ℝ
  c₂ : ℝ
  α : Ω → ℝ
  β : Ω → ℝ
  a₀ : Ω → ℝ
  b₀ : Ω → ℝ

-- Realized benefit B(q) = b₀ + (b₁ + β)(q - qhat) - (b₂/2)(q - qhat)^2.
private noncomputable def benefit {Ω : Type*} (M : QuadraticModel Ω) (ω : Ω) (q : ℝ) : ℝ :=
  M.b₀ ω + (M.b₁ + M.β ω) * (q - M.qhat) - M.b₂ / 2 * (q - M.qhat) ^ 2

-- Realized cost C(q) = a₀ + (c₁ + α)(q - qhat) + (c₂/2)(q - qhat)^2.
private noncomputable def cost {Ω : Type*} (M : QuadraticModel Ω) (ω : Ω) (q : ℝ) : ℝ :=
  M.a₀ ω + (M.c₁ + M.α ω) * (q - M.qhat) + M.c₂ / 2 * (q - M.qhat) ^ 2

-- Firms' response to the price p, where marginal cost equals p.
private noncomputable def firmQuantity {Ω : Type*} (M : QuadraticModel Ω) (p : ℝ) (ω : Ω) :
    ℝ :=
  M.qhat + (p - M.c₁ - M.α ω) / M.c₂

-- Expected net benefit of the quantity instrument q.
private noncomputable def quantityValue {Ω : Type*} [MeasurableSpace Ω] (M : QuadraticModel Ω)
    (P : Measure Ω) (q : ℝ) : ℝ :=
  ∫ ω, (benefit M ω q - cost M ω q) ∂P

-- Expected net benefit of the price instrument p.
private noncomputable def priceValue {Ω : Type*} [MeasurableSpace Ω] (M : QuadraticModel Ω)
    (P : Measure Ω) (p : ℝ) : ℝ :=
  ∫ ω, (benefit M ω (firmQuantity M p ω) - cost M ω (firmQuantity M p ω)) ∂P

/-- **Weitzman's prices versus quantities theorem, as a statement to prove.** Let $(\Omega, P)$ be a
probability space. In Weitzman's quadratic model, benefit and cost at quantity $q$ are
$B(q) = b_0 + (b_1 + \beta)(q - \hat q) - \frac{b_2}{2}(q - \hat q)^2$ and
$C(q) = a_0 + (c_1 + \alpha)(q - \hat q) + \frac{c_2}{2}(q - \hat q)^2$, with real constants
$\hat q, b_1, c_1, b_2, c_2$ and real random variables $\alpha, \beta, a_0, b_0$ on $\Omega$. Under
the price $p$ firms produce $h(p) = \hat q + (p - c_1 - \alpha)/c_2$. The quantity instrument $q$
has expected net benefit $\mathbb{E}[B(q) - C(q)]$, and the price instrument $p$ has expected net
benefit $\mathbb{E}[B(h(p)) - C(h(p))]$. Assume $b_2 > 0$, $c_2 > 0$, $b_1 = c_1$, that
$\alpha, \beta, a_0, b_0$ are square integrable, and that
$\mathbb{E}[\alpha] = \mathbb{E}[\beta] = 0$. Then:
(1) for all $p$, $q$ and every outcome, $p q - C(q) \le p\, h(p) - C(h(p))$;
(2) the expected net benefit of the quantity instrument is largest at $q = \hat q$, and that
of the price instrument at $p = c_1$;
(3) the comparative advantage of prices over quantities, the expected net benefit of the
price $c_1$ minus that of the quantity $\hat q$, is
$$\Delta = \frac{\mathbb{E}[\alpha^2] (c_2 - b_2)}{2 c_2^2}
  - \frac{\mathbb{E}[\alpha \beta]}{c_2};$$
(4) if $\mathbb{E}[\alpha \beta] = 0$ and $\mathbb{E}[\alpha^2] > 0$, the price instrument is
strictly better if and only if $b_2 < c_2$, and the two are equally good when $b_2 = c_2$.

Source: M. L. Weitzman, *Prices vs. Quantities*, The Review of Economic Studies 41(4)
(1974), 477–491, https://doi.org/10.2307/2296698; Section III, equations (5)–(20),
pp. 483–484, and Section IV with its footnote on correlated cost and benefit shocks,
p. 485. -/
public theorem_wanted weitzman_prices_vs_quantities
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : QuadraticModel Ω) (hb₂ : 0 < M.b₂) (hc₂ : 0 < M.c₂) (hb₁c₁ : M.b₁ = M.c₁)
    (hα : MemLp M.α 2 P) (hβ : MemLp M.β 2 P) (ha₀ : MemLp M.a₀ 2 P) (hb₀ : MemLp M.b₀ 2 P)
    (hEα : ∫ ω, M.α ω ∂P = 0) (hEβ : ∫ ω, M.β ω ∂P = 0) :
    (∀ p q ω, p * q - cost M ω q ≤
      p * firmQuantity M p ω - cost M ω (firmQuantity M p ω)) ∧
    (∀ q, quantityValue M P q ≤ quantityValue M P M.qhat) ∧
    (∀ p, priceValue M P p ≤ priceValue M P M.c₁) ∧
    priceValue M P M.c₁ - quantityValue M P M.qhat =
      (∫ ω, M.α ω ^ 2 ∂P) * (M.c₂ - M.b₂) / (2 * M.c₂ ^ 2) -
        (∫ ω, M.α ω * M.β ω ∂P) / M.c₂ ∧
    ((∫ ω, M.α ω * M.β ω ∂P) = 0 → 0 < ∫ ω, M.α ω ^ 2 ∂P →
      (quantityValue M P M.qhat < priceValue M P M.c₁ ↔ M.b₂ < M.c₂) ∧
      (M.b₂ = M.c₂ → priceValue M P M.c₁ = quantityValue M P M.qhat))

end WantedExt.Economics.WeitzmanPricesQuantitiesWanted
