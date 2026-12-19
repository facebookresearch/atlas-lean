/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory

namespace WantedExt.Economics.BernardReddingSchottWanted

inductive Country where
  | home
  | foreign

def Country.other : Country → Country
  | .home => .foreign
  | .foreign => .home

inductive Industry where
  | one
  | two

inductive TradeRegime where
  | autarky
  | costlessFreeTrade

structure Parameters where
  skilledLabor : Country → ℝ
  unskilledLabor : Country → ℝ
  skilledWage : Country → ℝ
  unskilledWage : Country → ℝ
  expenditure : Country → ℝ
  expenditureShare : Industry → ℝ
  factorIntensity : Industry → ℝ
  fixedCost : Industry → ℝ
  entryCost : Industry → ℝ
  rho : ℝ
  sigma : ℝ
  delta : ℝ
  density : ℝ → ℝ
  distribution : ℝ → ℝ

noncomputable def unitFactorCost (p : Parameters) (c : Country) (i : Industry) : ℝ :=
  p.skilledWage c ^ p.factorIntensity i *
    p.unskilledWage c ^ (1 - p.factorIntensity i)

def survivingShare (p : Parameters) (x : ℝ) : ℝ := 1 - p.distribution x

structure ValidParameters (p : Parameters) : Prop where
  endowmentsPositive : ∀ c, 0 < p.skilledLabor c ∧ 0 < p.unskilledLabor c
  wagesPositive : ∀ c, 0 < p.skilledWage c ∧ 0 < p.unskilledWage c
  expenditurePositive : ∀ c, 0 < p.expenditure c
  numeraire : p.skilledWage .home = 1
  sharesPositive : ∀ i, p.expenditureShare i ∈ Set.Ioo 0 1
  sharesSum : p.expenditureShare .one + p.expenditureShare .two = 1
  elasticity : p.rho ∈ Set.Ioo 0 1 ∧ p.sigma = 1 / (1 - p.rho) ∧ 1 < p.sigma
  factorIntensities : 1 > p.factorIntensity .one ∧
    p.factorIntensity .one > p.factorIntensity .two ∧ 0 < p.factorIntensity .two
  costsPositive : ∀ i, 0 < p.fixedCost i ∧ 0 < p.entryCost i
  deathProbability : p.delta ∈ Set.Ioo 0 1
  densityNonnegative : ∀ x : ℝ, 0 < x → 0 ≤ p.density x
  densityIntegrable : IntegrableOn p.density (Set.Ioi 0) volume
  densityNormalized : (∫ x in Set.Ioi (0 : ℝ), p.density x) = 1
  distributionFormula : ∀ x : ℝ,
    p.distribution x = ∫ y in Set.Ioi (0 : ℝ) ∩ Set.Iic x, p.density y

structure ModelData where
  varietyMass : Country → Industry → ℝ
  compositeConsumption : Country → Industry → (ℝ → ℝ) → ℝ
  utility : Country → (Industry → ℝ) → ℝ
  industryExpenditure : Country → Industry → ℝ
  productionCost : Country → Industry → ℝ → ℝ → ℝ
  price : Country → Industry → Country → ℝ → ℝ
  entryCost : Country → Industry → ℝ
  feasibleEntryMass : Country → Industry → Set ℝ
  revenueScale : Country → Industry → Country → ℝ
  marketRevenue : Country → Industry → Country → ℝ → ℝ
  revenue : Country → Industry → ℝ → ℝ
  profit : Country → Industry → ℝ → ℝ
  Produces : Country → Industry → ℝ → Prop
  Serves : Country → Industry → Country → ℝ → Prop
  deathProbability : Country → Industry → ℝ → ℝ
  firmValue : Country → Industry → ℝ → ℝ
  cutoff : Country → Industry → ℝ
  producingFirmMass : Country → Industry → ℝ
  entrantFlow : Country → Industry → ℝ
  averageProfit : Country → Industry → ℝ
  averageProductivity : Country → Industry → ℝ → ℝ

def IsSteadyState (p : Parameters) (data : ModelData) (c : Country) (i : Industry) : Prop :=
  p.delta * data.producingFirmMass c i =
    data.entrantFlow c i * survivingShare p (data.cutoff c i)

structure ModelConditions (p : Parameters) (regime : TradeRegime) (data : ModelData) : Prop where
  varietyMassNonnegative : ∀ c i, 0 ≤ data.varietyMass c i
  cesPreferences : ∀ (c : Country) (i : Industry) (q : ℝ → ℝ),
    (∀ v ∈ Set.Ioo 0 (data.varietyMass c i), 0 ≤ q v) →
    IntegrableOn (fun v => q v ^ p.rho) (Set.Ioo 0 (data.varietyMass c i)) volume →
    data.compositeConsumption c i q =
      (∫ v in Set.Ioo (0 : ℝ) (data.varietyMass c i), q v ^ p.rho) ^ (1 / p.rho)
  utilityFormula : ∀ (c : Country) (C : Industry → ℝ), (∀ i, 0 ≤ C i) →
    data.utility c C = C .one ^ p.expenditureShare .one * C .two ^ p.expenditureShare .two
  expenditureShares : ∀ c i,
    data.industryExpenditure c i = p.expenditureShare i * p.expenditure c
  technology : ∀ c i (q φ : ℝ), 0 ≤ q → 0 < φ →
    data.productionCost c i q φ = (p.fixedCost i + q / φ) * unitFactorCost p c i
  pricing : ∀ c i m (φ : ℝ), 0 < φ → data.Serves c i m φ →
    data.price c i m φ = unitFactorCost p c i / (p.rho * φ)
  entryCosts : ∀ c i, data.entryCost c i = p.entryCost i * unitFactorCost p c i
  unboundedEntry : ∀ c i, data.feasibleEntryMass c i = Set.Ici 0
  domesticScalePositive : ∀ c i, 0 < data.revenueScale c i c
  autarkyForeignScale : regime = .autarky →
    ∀ c i, data.revenueScale c i c.other = 0
  freeTradeForeignScale : regime = .costlessFreeTrade → ∀ c i,
    data.revenueScale c i c.other =
      data.revenueScale c i c * (p.expenditure c.other / p.expenditure c)
  marketRevenueFormula : ∀ c i m (φ : ℝ), 0 < φ →
    data.marketRevenue c i m φ = data.revenueScale c i m * φ ^ (p.sigma - 1)
  revenueSum : ∀ c i (φ : ℝ), 0 < φ →
    data.revenue c i φ = data.marketRevenue c i c φ + data.marketRevenue c i c.other φ
  autarkyRevenue : regime = .autarky → ∀ c i (φ : ℝ), 0 < φ →
    data.revenue c i φ = data.marketRevenue c i c φ
  freeTradeRevenue : regime = .costlessFreeTrade → ∀ c i (φ : ℝ), 0 < φ →
    data.revenue c i φ =
      data.marketRevenue c i c φ * (1 + p.expenditure c.other / p.expenditure c)
  profitFormula : ∀ c i (φ : ℝ), 0 < φ →
    data.profit c i φ = data.revenue c i φ / p.sigma - p.fixedCost i * unitFactorCost p c i
  productionRule : ∀ c i (φ : ℝ), 0 < φ →
    (data.Produces c i φ ↔ 0 ≤ data.profit c i φ)
  servedMarkets : ∀ c i m (φ : ℝ), 0 < φ →
    (data.Serves c i m φ ↔ data.Produces c i φ ∧ (m = c ∨ regime = .costlessFreeTrade))
  firmDeath : ∀ c i (φ : ℝ), 0 < φ → data.Produces c i φ →
    data.deathProbability c i φ = p.delta
  valueFormula : ∀ c i (φ : ℝ), 0 < φ →
    data.firmValue c i φ = max 0 (data.profit c i φ / p.delta)
  cutoffPositive : ∀ c i, 0 < data.cutoff c i
  zeroProfitCutoff : ∀ c i, data.profit c i (data.cutoff c i) = 0
  productionCutoff : ∀ c i (φ : ℝ), 0 < φ →
    (data.Produces c i φ ↔ data.cutoff c i ≤ φ)
  producingMassNonnegative : ∀ c i, 0 ≤ data.producingFirmMass c i
  entrantFlowNonnegative : ∀ c i, 0 ≤ data.entrantFlow c i
  positiveProductionSurvival : ∀ c i, 0 < data.producingFirmMass c i →
    0 < survivingShare p (data.cutoff c i)
  cutoffMomentIntegrable : ∀ c i, 0 < survivingShare p (data.cutoff c i) →
    IntegrableOn (fun φ => φ ^ (p.sigma - 1) * p.density φ) (Set.Ici (data.cutoff c i)) volume
  cutoffProfitIntegrable : ∀ c i, 0 < survivingShare p (data.cutoff c i) →
    IntegrableOn (fun φ => data.profit c i φ * p.density φ) (Set.Ici (data.cutoff c i)) volume
  averageProfitFormula : ∀ c i, 0 < survivingShare p (data.cutoff c i) →
    data.averageProfit c i =
      (∫ φ in Set.Ici (data.cutoff c i), data.profit c i φ * p.density φ) /
        survivingShare p (data.cutoff c i)
  freeEntry : ∀ c i, IsSteadyState p data c i → 0 < data.producingFirmMass c i →
    survivingShare p (data.cutoff c i) * data.averageProfit c i / p.delta = data.entryCost c i
  averageProductivityFormula : ∀ c i (x : ℝ), 0 < x → 0 < survivingShare p x →
    IntegrableOn (fun φ => φ ^ (p.sigma - 1) * p.density φ) (Set.Ici x) volume →
    data.averageProductivity c i x =
      ((1 / survivingShare p x) *
        ∫ φ in Set.Ici x, φ ^ (p.sigma - 1) * p.density φ) ^ (1 / (p.sigma - 1))

/-- **Bernard–Redding–Schott model of heterogeneous firms and factor abundance.**
The model is the correspondence
`model p regime = {data | ValidParameters p ∧ ModelConditions p regime data}`;
it defines admissible configurations without requiring this set to be nonempty.

Home and Foreign have positive skilled and unskilled labor endowments, positive
wages and expenditures; Home's skilled wage is one. The two positive expenditure
shares sum to one, `0 < ρ < 1`, `σ = 1 / (1 - ρ) > 1`, and `1 > β₁ > β₂ > 0`.
Fixed and entry costs are positive, and the common death probability lies in `(0, 1)`.
Write `a_ci = wS_c ^ β_i * wL_c ^ (1 - β_i)` and `S(x) = 1 - G(x)`.
The common density is nonnegative and Lebesgue-integrable on `(0, ∞)`, integrates
to one, and `G(x) = ∫ y in (0, ∞) ∩ (-∞, x], g(y) dy` for every real `x`.

Varieties are indexed by `(0, n_ci)` with finite nonnegative real mass `n_ci`.
For nonnegative consumption profiles with integrable `q ^ ρ`, the CES composite is
`C_ci = (∫ v in (0, n_ci), q(v) ^ ρ dv) ^ (1 / ρ)`.
For nonnegative composites, utility is `C_c1 ^ α₁ * C_c2 ^ α₂`;
industry expenditure is `α_i * R_c`. All powers are real powers.
For `q ≥ 0` and `φ > 0`, production costs `(f_i + q / φ) * a_ci`.
Each served market's price is `a_ci / (ρ * φ)` and entry costs `fe_i * a_ci`.
Every nonnegative potential entry mass is feasible, representing the unbounded fringe.

Potential market revenue at `φ > 0` is `A_cim * φ ^ (σ - 1)`, with `A_cic > 0`.
Under autarky `A_ci,other = 0`; under costless free trade it is
`A_cic * R_other / R_c`. Total revenue is the sum of the two market revenues:
domestic revenue under autarky and domestic revenue times `1 + R_other / R_c`
under free trade. For Home this ratio is `R^F / R^H`; for Foreign the roles reverse.
Profit is `r_ci(φ) / σ - f_i * a_ci`; production is exactly nonnegative profit.
A producing firm serves its domestic market and, exactly under free trade, the
other market. It dies with probability `δ`; its value is `max 0 (π_ci(φ) / δ)`.

Each cutoff `φ_ci* > 0` has zero profit and production is exactly `φ ≥ φ_ci*`.
Producing-firm mass `M_ci` and entrant flow `M_e,ci` are nonnegative, and positive
producing mass requires `S(φ_ci*) > 0`.
At cutoffs with positive survival, the productivity-moment and profit-density
integrands are integrable on `[φ_ci*, ∞)`, and
`π̄_ci = (∫ φ in [φ_ci*, ∞), π_ci(φ) * g(φ) dφ) / S(φ_ci*)`.
A country–industry pair is in steady state exactly when it satisfies the
stationary mass balance `δ * M_ci = M_e,ci * S(φ_ci*)`.
With positive producing mass a steady state satisfies `S(φ_ci*) * π̄_ci / δ = fe_i * a_ci`.
For every positive threshold `x` with `S(x) > 0` and integrable moment,
`φ̃_ci(x) = ((1 / S(x)) * ∫ φ in [x, ∞), φ ^ (σ - 1) * g(φ) dφ) ^ (1 / (σ - 1))`.
These integrability and positivity requirements, the variety indexing and the
steady-state mass balance are explicit domain conventions.
Lebesgue-null endpoints do not affect the displayed integrals. Costs and potential revenues are
specified before the production decision; formulas outside their stated domains
are unrestricted.

Source: A. B. Bernard, S. J. Redding and P. K. Schott, "Comparative advantage and
heterogeneous firms", Review of Economic Studies 74(1):31–66 (2007),
https://doi.org/10.1111/j.1467-937X.2007.00413.x, Sections 2.1–2.2, equations
(2)–(12), and the autarky equilibrium in Section 3. -/
def_wanted bernardReddingSchottModel :
    { model : Parameters → TradeRegime → Set ModelData //
      ∀ (p : Parameters) (regime : TradeRegime) (data : ModelData),
        data ∈ model p regime ↔ ValidParameters p ∧ ModelConditions p regime data }

end WantedExt.Economics.BernardReddingSchottWanted
