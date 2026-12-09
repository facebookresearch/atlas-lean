/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Risk.ArrowPratt
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff

namespace WantedExt.Economics.TechniqueChoiceEquilibriumWanted

noncomputable section

def techSet (n : ℕ) (abar : Fin n → ℝ) (i : Fin n) : Set (Fin n → ℝ) :=
  { α : Fin n → ℝ | (∀ j : Fin n, 0 ≤ α j ∧ α j ≤ 1) ∧ ∑ j, α j ≤ abar i }

def zetaFactor (n : ℕ) (α : Fin n → ℝ) : ℝ :=
  ((1 - ∑ j, α j) ^ (1 - ∑ j, α j) * ∏ j, α j ^ α j)⁻¹

def production (n : ℕ) (techProd : Fin n → (Fin n → ℝ) → ℝ) (i : Fin n)
    (α : Fin n → ℝ) (eps : ℝ) (L : ℝ) (X : Fin n → ℝ) : ℝ :=
  Real.exp eps * techProd i α * zetaFactor n α * L ^ (1 - ∑ j, α j) *
    ∏ j, X j ^ α j

def unitCost (n : ℕ) (techProd : Fin n → (Fin n → ℝ) → ℝ) (i : Fin n)
    (α : Fin n → ℝ) (eps : ℝ) (P : Fin n → ℝ) : ℝ :=
  sInf { c : ℝ | ∃ L : ℝ, ∃ X : Fin n → ℝ,
    0 ≤ L ∧ (∀ j : Fin n, 0 ≤ X j) ∧
      1 ≤ production n techProd i α eps L X ∧ c = L + ∑ j, P j * X j }

def gdpIndex (n : ℕ) (beta : Fin n → ℝ) (C : Fin n → ℝ) : ℝ :=
  ∏ i, (C i / beta i) ^ beta i

def priceIndex (n : ℕ) (beta : Fin n → ℝ) (P : Fin n → ℝ) : ℝ :=
  ∏ i, P i ^ beta i

def sdf (n : ℕ) (beta : Fin n → ℝ) (rho : ℝ) (P C : Fin n → ℝ) : ℝ :=
  deriv (MathlibExt.Economics.Risk.crraUtility rho) (gdpIndex n beta C) /
    priceIndex n beta P

def shockLaw (n : ℕ) (mu : EuclideanSpace ℝ (Fin n))
    (cov : Matrix (Fin n) (Fin n) ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian mu cov

structure Economy (n : ℕ) where
  abar : Fin n → ℝ
  abar_pos : ∀ i : Fin n, 0 < abar i
  abar_lt : ∀ i : Fin n, abar i < 1
  techProd : Fin n → (Fin n → ℝ) → ℝ
  techProd_pos : ∀ (i : Fin n) (α : Fin n → ℝ),
    α ∈ techSet n abar i → 0 < techProd i α
  techProd_smooth : ∀ i : Fin n, ContDiffOn ℝ ∞ (techProd i) (techSet n abar i)
  techProd_logConcave : ∀ i : Fin n,
    StrictConcaveOn ℝ (techSet n abar i) (fun α => Real.log (techProd i α))
  mu : EuclideanSpace ℝ (Fin n)
  cov : Matrix (Fin n) (Fin n) ℝ
  cov_pos : cov.PosDef
  beta : Fin n → ℝ
  beta_pos : ∀ i : Fin n, 0 < beta i
  beta_sum : ∑ i, beta i = 1
  rho : ℝ
  rho_ge : 1 ≤ rho

structure Allocations (n : ℕ) where
  tech : Fin n → Fin n → ℝ
  price : EuclideanSpace ℝ (Fin n) → Fin n → ℝ
  cons : EuclideanSpace ℝ (Fin n) → Fin n → ℝ
  labor : EuclideanSpace ℝ (Fin n) → Fin n → ℝ
  interm : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ
  output : EuclideanSpace ℝ (Fin n) → Fin n → ℝ

def allocationsMeasurable (n : ℕ) (a : Allocations n) : Prop :=
  Measurable a.price ∧ Measurable a.cons ∧ Measurable a.labor ∧
    Measurable a.interm ∧ Measurable a.output

def profitPayoff (n : ℕ) (E : Economy n) (a : Allocations n) (i : Fin n)
    (α : Fin n → ℝ) (ε : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sdf n E.beta E.rho (a.price ε) (a.cons ε) * a.output ε i *
    (a.price ε i - unitCost n E.techProd i α (ε i) (a.price ε))

def expectedProfit (n : ℕ) (E : Economy n) (a : Allocations n) (i : Fin n)
    (α : Fin n → ℝ) : ℝ :=
  ∫ ε, profitPayoff n E a i α ε ∂(shockLaw n E.mu E.cov)

def techniqueOptimal (n : ℕ) (E : Economy n) (a : Allocations n) : Prop :=
  ∀ i : Fin n,
    a.tech i ∈ techSet n E.abar i ∧
      (∀ α ∈ techSet n E.abar i,
        Integrable (profitPayoff n E a i α) (shockLaw n E.mu E.cov)) ∧
      IsMaxOn (expectedProfit n E a i) (techSet n E.abar i) (a.tech i)

def costFeasible (n : ℕ) (E : Economy n) (a : Allocations n)
    (ε : EuclideanSpace ℝ (Fin n)) (i : Fin n) : Set (ℝ × (Fin n → ℝ)) :=
  { p : ℝ × (Fin n → ℝ) | 0 ≤ p.1 ∧ (∀ j : Fin n, 0 ≤ p.2 j) ∧
    1 ≤ production n E.techProd i (a.tech i) (ε i) p.1 p.2 }

def inputCost (n : ℕ) (P : Fin n → ℝ) (p : ℝ × (Fin n → ℝ)) : ℝ :=
  p.1 + ∑ j, P j * p.2 j

def unitDemands (n : ℕ) (a : Allocations n) (ε : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : ℝ × (Fin n → ℝ) :=
  (a.labor ε i / a.output ε i, fun j => a.interm ε i j / a.output ε i)

def factorDemandsOptimal (n : ℕ) (E : Economy n) (a : Allocations n) : Prop :=
  ∀ (ε : EuclideanSpace ℝ (Fin n)) (i : Fin n),
    unitDemands n a ε i ∈ costFeasible n E a ε i ∧
      IsMinOn (inputCost n (a.price ε)) (costFeasible n E a ε i)
        (unitDemands n a ε i)

def householdBudget (n : ℕ) (P : Fin n → ℝ) : Set (Fin n → ℝ) :=
  { C : Fin n → ℝ | (∀ i : Fin n, 0 < C i) ∧ ∑ i, P i * C i ≤ 1 }

def householdOptimal (n : ℕ) (E : Economy n) (a : Allocations n) : Prop :=
  ∀ ε : EuclideanSpace ℝ (Fin n),
    a.cons ε ∈ householdBudget n (a.price ε) ∧
      IsMaxOn (fun C => MathlibExt.Economics.Risk.crraUtility E.rho
        (gdpIndex n E.beta C))
        (householdBudget n (a.price ε)) (a.cons ε)

def unitCostPricing (n : ℕ) (E : Economy n) (a : Allocations n) : Prop :=
  ∀ (ε : EuclideanSpace ℝ (Fin n)) (i : Fin n),
    a.price ε i = unitCost n E.techProd i (a.tech i) (ε i) (a.price ε)

def marketsClear (n : ℕ) (E : Economy n) (a : Allocations n) : Prop :=
  (∀ (ε : EuclideanSpace ℝ (Fin n)) (i : Fin n),
    0 ≤ a.labor ε i ∧ (∀ j : Fin n, 0 ≤ a.interm ε i j) ∧
      0 < a.output ε i ∧
      a.cons ε i + ∑ j, a.interm ε j i = a.output ε i ∧
      a.output ε i = production n E.techProd i (a.tech i) (ε i)
        (a.labor ε i) (a.interm ε i)) ∧
    ∀ ε : EuclideanSpace ℝ (Fin n), ∑ i, a.labor ε i = 1

/-- **Technique choice under uncertainty and equilibrium.** With `1 ≤ n` sectors
indexed by `Fin n`, each sector's representative firm chooses a technique
`αᵢ ∈ Aᵢ = {α ∈ [0, 1]ⁿ : ∑ⱼ αⱼ ≤ ᾱᵢ}` with `0 < ᾱᵢ < 1`, and produces
`F(αᵢ, Lᵢ, Xᵢ) = e^εᵢ Aᵢ(αᵢ) ζ(αᵢ) Lᵢ^(1 - ∑α) ∏ⱼ Xⱼ^αⱼ` where
`ζ(αᵢ)⁻¹ = (1 - ∑ⱼ αⱼ)^(1 - ∑ⱼ αⱼ) ∏ⱼ αⱼ^αⱼ`.
Each `Aᵢ` is smooth on `Aᵢ` with strictly concave `log Aᵢ` on `Aᵢ`
(Assumption 1); both regularity conditions are on the feasible set.
Shocks are jointly normal, `ε ~ N(μ, Σ)` with `Σ` positive definite.
A risk-averse representative household supplies one unit of labor inelastically
and derives utility `u(∏ᵢ (Cᵢ/βᵢ)^βᵢ)` from CRRA felicity `u` with `ρ ≥ 1`
(`u(Y) = Y^(1-ρ)/(1-ρ)` for `ρ > 1`, `u(Y) = log Y` for `ρ = 1`),
shares `βᵢ > 0` with `∑ β = 1`, choosing a strictly positive consumption
bundle subject to `∑ᵢ PᵢCᵢ ≤ 1` in every state;
with the wage as numeraire, GDP is `Y = ∏ᵢ (Cᵢ/βᵢ)^βᵢ`, `P = ∏ᵢ Pᵢ^βᵢ`,
and the stochastic discount factor is `Λ = u′(Y)/P`.
Techniques are chosen before `ε` is realized and quantities after.
The unit cost is `Kᵢ(αᵢ, P) = inf{Lᵢ + ∑ⱼ PⱼXⱼ : Lᵢ ≥ 0, Xᵢ ≥ 0, F(αᵢ, Lᵢ, Xᵢ) ≥ 1}`.
An equilibrium is a technique profile `α*` and a stochastic tuple
`(P*, C*, L*, X*, Q*)` with nonnegative labor and intermediate inputs and
strictly positive consumption and output such that: (1) each `α*ᵢ` maximizes
`E[Λ*Q*ᵢ(P*ᵢ - Kᵢ(αᵢ, P*))]` over `αᵢ ∈ Aᵢ`, given `P*`, `Q*ᵢ` and
`Λ* = u′(Y*)/P*`; (2) `L*ᵢ/Q*ᵢ` and `X*ᵢ/Q*ᵢ` attain the unit-cost infimum
under `α*ᵢ` at prices `P*`; (3) `C*` maximizes household utility over strictly
positive bundles subject to its budget constraint at prices `P*`;
(4) `P*ᵢ = Kᵢ(α*ᵢ, P*)`; (5) `C*ᵢ + ∑ⱼX*ⱼᵢ = Q*ᵢ = F(α*ᵢ, L*ᵢ, X*ᵢ)` for every
`i` and `∑ᵢ L*ᵢ = 1`.
The predicate `Eq` holds exactly of the profiles and tuples satisfying (1)–(5)
together with measurability of the stochastic tuple.

Technical precisions: conditions (2)–(5) hold in every state; the household's
budget set contains only strictly positive consumption bundles, so GDP is
strictly positive at every feasible bundle; labor and intermediate inputs are
nonnegative and output is strictly positive in every state; the unit cost is
the infimum (`sInf`) over nonnegative input bundles producing at least one
unit, attained in equilibrium by (2); the realized shock coordinate is an
explicit argument of production and unit cost, so the page's `Kᵢ(αᵢ, P)` is
evaluated state-by-state; `Aᵢ > 0` on `Aᵢ`; each technique's expected payoff
is integrable, so `E[·]` is the Bochner integral against `N(μ, Σ)`;
real powers use `0 ^ 0 = 1`. No existence result is asserted.

Source: A. Kopytov, B. Mishra, K. Nimark and M. Taschereau-Dumouchel,
"Endogenous production networks under supply chain uncertainty",
Econometrica 92(5):1621–1659, 2024, Section 2 (techniques and the production
function (1), Assumption 1, normal shocks, household preferences (3)–(6),
unit costs (7)–(8), technique choice (9), unit-cost pricing (10) and
Definition 1). https://doi.org/10.3982/ECTA20629
-/
public def_wanted techniqueChoiceEquilibrium (n : ℕ) (_hn : 1 ≤ n) (E : Economy n) :
  { Eq : Allocations n → Prop //
    ∀ a : Allocations n, Eq a ↔
      allocationsMeasurable n a ∧
      techniqueOptimal n E a ∧
      factorDemandsOptimal n E a ∧
      householdOptimal n E a ∧
      unitCostPricing n E a ∧
      marketsClear n E a }

end

end WantedExt.Economics.TechniqueChoiceEquilibriumWanted
