/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Domains.Economics.Producer.CobbDouglasCost

set_option autoImplicit false

@[expose] public noncomputable section

namespace WantedExt.Economics.NestedCESProductionNetworkEconomyWanted

open scoped BigOperators

structure EquilibriumState (N : ℕ) where
  price : Fin N → ℝ
  wage : ℝ
  output : Fin N → ℝ
  inputs : Fin N → Fin N → ℝ
  consumption : Fin N → ℝ
  labor : Fin N → ℝ

structure Economy (N : ℕ) where
  productivity : Fin N → ℝ
  inputWeight : Fin N → Fin N → ℝ
  alpha : ℝ
  elasticity : Fin N → ℝ
  consumptionWeight : Fin N → ℝ
  units_pos : 0 < N
  productivity_pos : ∀ i, 0 < productivity i
  inputWeight_nonneg : ∀ i j, 0 ≤ inputWeight i j
  inputWeight_sum : ∀ i, (∑ j, inputWeight i j) = 1
  laborShare_pos : 0 < 1 - alpha
  laborShare_le_one : 1 - alpha ≤ 1
  elasticity_pos : ∀ i, 0 < elasticity i
  consumptionWeight_nonneg : ∀ i, 0 ≤ consumptionWeight i
  consumptionWeight_sum : (∑ i, consumptionWeight i) = 1

def cesNormalization (alpha : ℝ) : ℝ :=
  Real.rpow (1 - alpha) (-(1 - alpha)) * Real.rpow alpha (-alpha)

def cesMaterialAggregator {N : ℕ} (E : Economy N) (i : Fin N)
    (x : Fin N → ℝ) : ℝ := by
  classical
  exact
    if E.elasticity i = 1 then
      ∏ j ∈ Finset.univ.filter (fun j => 0 < E.inputWeight i j),
        Real.rpow (x j / E.inputWeight i j) (E.inputWeight i j)
    else if E.elasticity i < 1 ∧ ∃ j, 0 < E.inputWeight i j ∧ x j = 0 then
      0
    else
      Real.rpow
        (∑ j ∈ Finset.univ.filter (fun j => 0 < E.inputWeight i j),
          Real.rpow (E.inputWeight i j) (1 / E.elasticity i) *
            Real.rpow (x j) ((E.elasticity i - 1) / E.elasticity i))
        (E.elasticity i / (E.elasticity i - 1))

def cesProduction {N : ℕ} (E : Economy N) (i : Fin N) (l : ℝ)
    (x : Fin N → ℝ) : ℝ := by
  classical
  exact if E.alpha = 0 then E.productivity i * l else
    cesNormalization E.alpha * E.productivity i * Real.rpow l (1 - E.alpha) *
      Real.rpow (cesMaterialAggregator E i x) E.alpha

def cobbDouglasUtility {N : ℕ} (E : Economy N) (c : Fin N → ℝ) : ℝ :=
  MathlibExt.Economics.Producer.cobbDouglas 1 E.consumptionWeight c

def firmProfit {N : ℕ} (p : Fin N → ℝ) (w : ℝ) (i : Fin N)
    (y l : ℝ) (x : Fin N → ℝ) : ℝ :=
  p i * y - w * l - ∑ j, p j * x j

def consumerIncome {N : ℕ} (q : EquilibriumState N) : ℝ :=
  q.wage + ∑ i, firmProfit q.price q.wage i (q.output i) (q.labor i) (q.inputs i)

def equilibriumConditions {N : ℕ} (E : Economy N) (q : EquilibriumState N) : Prop :=
  (∀ i, 0 ≤ q.price i) ∧ 0 ≤ q.wage ∧
  (∀ i, 0 ≤ q.output i) ∧ (∀ i j, 0 ≤ q.inputs i j) ∧
  (∀ i, 0 ≤ q.consumption i) ∧ (∀ i, 0 ≤ q.labor i) ∧
  (∀ i, q.output i = cesProduction E i (q.labor i) (q.inputs i)) ∧
  (∀ (i : Fin N) (l : ℝ) (x : Fin N → ℝ),
    0 ≤ l → (∀ j, 0 ≤ x j) →
      firmProfit q.price q.wage i (cesProduction E i l x) l x ≤
        firmProfit q.price q.wage i (q.output i) (q.labor i) (q.inputs i)) ∧
  (∑ i, q.price i * q.consumption i) ≤ consumerIncome q ∧
  (∀ c : Fin N → ℝ, (∀ i, 0 ≤ c i) →
    (∑ i, q.price i * c i) ≤ consumerIncome q →
      cobbDouglasUtility E c ≤ cobbDouglasUtility E q.consumption) ∧
  (∀ i, q.output i = q.consumption i + ∑ j, q.inputs j i) ∧
  (∑ i, q.labor i) = 1

/-- **Nested CES production network economy.** For arbitrary admissible data
`E : Economy N`, the competitive-equilibrium predicate is `equilibriumConditions E`.
The returned predicate is constrained to equal this definition. The input data are a
positive finite number `N` of goods and production units, productivities `Zᵢ > 0`,
material weights `Aᵢⱼ ≥ 0` with `∑ⱼ Aᵢⱼ = 1`, labor share `0 < 1 - α ≤ 1`,
elasticities `σᵢ > 0`, and consumer weights `βᵢ ≥ 0` with `∑ᵢ βᵢ = 1`.

For nonnegative inputs, production is `Yᵢ = ζ Zᵢ Lᵢ^(1-α) Mᵢ(Xᵢ)^α`, where
`ζ = (1-α)^(-(1-α)) α^(-α)` and, when the elasticity is greater than one, or is
less than one and every positive-weight input is strictly positive,
`Mᵢ(Xᵢ) = (∑ⱼ Aᵢⱼ^(1/σᵢ) Xᵢⱼ^((σᵢ-1)/σᵢ))^(σᵢ/(σᵢ-1))`.
Only positive-weight inputs enter this sum. When `σᵢ < 1`, a zero positive-weight
input gives `Mᵢ = 0`. When `σᵢ = 1`,
`Mᵢ(Xᵢ) = ∏_{j : Aᵢⱼ > 0} (Xᵢⱼ/Aᵢⱼ)^Aᵢⱼ`. When `α = 0`, production is `Zᵢ Lᵢ`.
Utility is `U(C) = ∏ᵢ Cᵢ^βᵢ`, with the real-power convention `0^0 = 1`.

Prices, wage and quantities are nonnegative. Each firm maximizes
`Pᵢ Yᵢ - W Lᵢ - ∑ⱼ Pⱼ Xᵢⱼ` over all nonnegative labor and material inputs.
The consumer supplies one unit of labor inelastically. This formulation includes
all firm profits in the consumer’s budget, in addition to the wage. The consumer
maximizes utility over all nonnegative bundles satisfying
`∑ᵢ Pᵢ Cᵢ ≤ W + ∑ᵢ (Pᵢ Yᵢ - W Lᵢ - ∑ⱼ Pⱼ Xᵢⱼ)`.
Goods and labor clear: `Yᵢ = Cᵢ + ∑ⱼ Xⱼᵢ` and `∑ᵢ Lᵢ = 1`.

Source: I. Dew-Becker, "Tail risk in production networks", Econometrica 91(6),
2089–2123 (2023), Section 2, published pp. 2093–2095,
https://doi.org/10.3982/ECTA21064. -/
def_wanted nestedCESProductionNetworkEconomy {N : ℕ} (E : Economy N) :
    {isCompetitiveEquilibrium : EquilibriumState N → Prop //
      isCompetitiveEquilibrium = equilibriumConditions E}

end WantedExt.Economics.NestedCESProductionNetworkEconomyWanted
