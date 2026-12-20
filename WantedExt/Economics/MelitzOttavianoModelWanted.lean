/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Filter.Extr

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace MathlibExt.Economics.MelitzOttavianoModelWanted

structure ModelData (Country Variety : Type*) [MeasurableSpace Variety] where
  population : Country → ℝ
  laborEndowment : Country → ℝ
  varieties : Country → Set Variety
  varietyMeasure : Country → Measure Variety
  alpha : ℝ
  gamma : ℝ
  eta : ℝ
  utility : Country → ℝ → (Variety → ℝ) → ℝ
  consumption : Country → Variety → ℝ
  numeraireConsumption : Country → ℝ
  numeraireOutput : Country → ℝ
  numerairePrice : Country → ℝ
  wage : Country → ℝ
  numeraireLabor : Country → ℝ → ℝ
  productionLabor : ℝ → ℝ → ℝ
  entryCost : ℝ
  maximumCost : ℝ
  costDistribution : Measure ℝ
  origin : Variety → Country
  cost : Variety → ℝ
  tradeCost : Country → Country → ℝ
  shipping : Country → Country → ℝ → ℝ
  demand : Country → ℝ → ℝ
  firmPrice : Country → Country → ℝ → ℝ
  domesticCutoff : Country → ℝ

noncomputable def aggregateConsumption
    {Country Variety : Type*} [MeasurableSpace Variety]
    (m : ModelData Country Variety) (i : Country) : ℝ :=
  ∫ ω in m.varieties i, m.consumption i ω ∂m.varietyMeasure i

noncomputable def chokePrice
    {Country Variety : Type*} [MeasurableSpace Variety]
    (m : ModelData Country Variety) (i : Country) : ℝ :=
  m.alpha - m.eta * aggregateConsumption m i

noncomputable def marketDemand
    {Country Variety : Type*} [MeasurableSpace Variety]
    (m : ModelData Country Variety) (n : Country) (p : ℝ) : ℝ :=
  m.population n * m.demand n p

noncomputable def deliveredCost
    {Country Variety : Type*} [MeasurableSpace Variety]
    (m : ModelData Country Variety) (n i : Country) (c : ℝ) : ℝ :=
  m.tradeCost n i * c

noncomputable def marketProfit
    {Country Variety : Type*} [MeasurableSpace Variety]
    (m : ModelData Country Variety) (n i : Country) (c p : ℝ) : ℝ :=
  (p - deliveredCost m n i c) * marketDemand m n p

noncomputable def operatingProfit
    {Country Variety : Type*} [MeasurableSpace Variety]
    (m : ModelData Country Variety) (n i : Country) (c : ℝ) : ℝ :=
  marketProfit m n i c (m.firmPrice n i c)

noncomputable def entrantProfit
    {Country Variety : Type*} [Fintype Country] [MeasurableSpace Variety]
    (m : ModelData Country Variety) (i : Country) (c : ℝ) : ℝ :=
  ∑ n, operatingProfit m n i c

structure ModelConditions
    {Country Variety : Type*} [Fintype Country] [MeasurableSpace Variety]
    (m : ModelData Country Variety) : Prop where
  population_pos : ∀ i, 0 < m.population i
  labor_endowment : ∀ i, m.laborEndowment i = 1
  parameters_pos : 0 < m.alpha ∧ 0 < m.gamma ∧ 0 < m.eta
  varieties_measurable : ∀ i, MeasurableSet (m.varieties i)
  consumption_nonneg : ∀ i ω, 0 ≤ m.consumption i ω
  unavailable_consumption : ∀ i ω, ω ∉ m.varieties i → m.consumption i ω = 0
  consumption_integrable : ∀ i,
    Integrable (m.consumption i) ((m.varietyMeasure i).restrict (m.varieties i))
  squared_consumption_integrable : ∀ i,
    Integrable (fun ω => (m.consumption i ω) ^ 2)
      ((m.varietyMeasure i).restrict (m.varieties i))
  utility_eq : ∀ i q₀ q,
    0 ≤ q₀ → (∀ ω ∈ m.varieties i, 0 ≤ q ω) →
    Integrable q ((m.varietyMeasure i).restrict (m.varieties i)) →
    Integrable (fun ω => (q ω) ^ 2)
      ((m.varietyMeasure i).restrict (m.varieties i)) →
    m.utility i q₀ q = q₀ + m.alpha * (∫ ω in m.varieties i, q ω ∂m.varietyMeasure i) -
      m.gamma / 2 * (∫ ω in m.varieties i, (q ω) ^ 2 ∂m.varietyMeasure i) -
      m.eta / 2 * (∫ ω in m.varieties i, q ω ∂m.varietyMeasure i) ^ 2
  numeraire : ∀ i,
    0 < m.numeraireConsumption i ∧ 0 < m.numeraireOutput i ∧
      m.numerairePrice i = 1 ∧ m.wage i = 1
  numeraire_technology : ∀ i y, 0 ≤ y → m.numeraireLabor i y = y
  numeraire_competition : ∀ i,
    IsMaxOn (fun y => m.numerairePrice i * y - m.wage i * m.numeraireLabor i y)
      (Set.Ici 0) (m.numeraireOutput i)
  production_technology : ∀ c y, 0 ≤ c → 0 ≤ y → m.productionLabor c y = c * y
  entry_cost_pos : 0 < m.entryCost
  maximum_cost_nonneg : 0 ≤ m.maximumCost
  cost_probability : IsProbabilityMeasure m.costDistribution
  cost_support : m.costDistribution (Set.Icc 0 m.maximumCost)ᶜ = 0
  variety_cost : ∀ ω, m.cost ω ∈ Set.Icc 0 m.maximumCost
  domestic_trade_cost : ∀ i, m.tradeCost i i = 1
  foreign_trade_cost : ∀ n i, n ≠ i → 1 < m.tradeCost n i
  trade_shipping : ∀ n i y, 0 ≤ y → m.shipping n i y = m.tradeCost n i * y
  demand_eq : ∀ n p, 0 ≤ p → m.demand n p = max 0 ((chokePrice m n - p) / m.gamma)
  consumption_demand : ∀ n ω, ω ∈ m.varieties n →
    m.consumption n ω = m.demand n (m.firmPrice n (m.origin ω) (m.cost ω))
  inverse_demand : ∀ n ω, ω ∈ m.varieties n → 0 < m.consumption n ω →
    m.firmPrice n (m.origin ω) (m.cost ω) =
      m.alpha - m.gamma * m.consumption n ω - m.eta * aggregateConsumption m n
  firm_price_nonneg : ∀ n i c, 0 ≤ c → 0 ≤ m.firmPrice n i c
  market_maximization : ∀ n i c, 0 ≤ c →
    IsMaxOn (marketProfit m n i c) (Set.Ici 0) (m.firmPrice n i c)
  no_sales_above_choke : ∀ n i c, 0 ≤ c → chokePrice m n < deliveredCost m n i c →
    marketDemand m n (m.firmPrice n i c) = 0
  domestic_cutoff : ∀ i,
    0 ≤ m.domesticCutoff i ∧ operatingProfit m i i (m.domesticCutoff i) = 0 ∧
      (∀ c, 0 ≤ c → c < m.domesticCutoff i → 0 < operatingProfit m i i c) ∧
      (∀ c, 0 ≤ c → m.domesticCutoff i < c →
        marketDemand m i (m.firmPrice i i c) = 0)
  profit_integrable : ∀ i n, Integrable (operatingProfit m n i) m.costDistribution
  entrant_profit_integrable : ∀ i, Integrable (entrantProfit m i) m.costDistribution
  free_entry : ∀ i, (∫ c, entrantProfit m i c ∂m.costDistribution) = m.entryCost

/-- **Melitz–Ottaviano model of heterogeneous firms with linear demand.**
The model is data satisfying `ModelConditions`: in a finite, nonempty set of countries,
positive populations of consumers each supply one unit of labor. Varieties lie in a measurable
space, with a specified measure and measurable availability set in each country. Consumption
is nonnegative, vanishes outside that set, and it and its square are integrable there.
For every nonnegative, integrable bundle with integrable square, preferences are
`Uᵢ(q₀,q) = q₀ + α ∫ q - (γ/2) ∫ q² - (η/2)(∫ q)²`, with `α, γ, η > 0`.
Aggregate per-consumer consumption is `Qᵢ = ∫ qᵢ`, and the choke price is `α - η Qᵢ`.
At nonnegative prices, per-consumer demand is `max 0 ((α - η Qᵢ - p)/γ)`; actual
consumption agrees with it. Inverse demand `p = α - γ qᵢ - η Qᵢ` applies only when `qᵢ > 0`.
Total demand is population times per-consumer demand.

Numeraire consumption and output are strictly positive in every country; its price and wages
are one. Its labor requirement is `y`, and competitive output maximizes `p₀ y - w y` over
`y ≥ 0`. Differentiated production requires `c y` units of labor. Entrants pay sunk labor cost
`f_E > 0` and draw `c` from a probability measure `G` with `G([0,c_M]ᶜ) = 0`, `c_M ≥ 0`;
realized variety costs lie in this interval.

Trade costs use destination first: `τₙᵢ > 1` for `n ≠ i`, and `τᵢᵢ = 1`. Shipping `τₙᵢ y`
units delivers `y` units, so delivered marginal cost is `τₙᵢ c`. Each hypothetical cost
`c ≥ 0` has a separate nonnegative price decision in each destination, maximizing
`(p - τₙᵢ c) Lₙ dₙ(p)` over all `p ≥ 0`, with destination demand held fixed. This expresses
segmented markets and monopolistic competition. Delivered costs above the choke price have
zero sales. The domestic cutoff is nonnegative, has zero operating profit, separates lower
costs with positive domestic operating profit from higher costs with zero domestic sales,
and is defined for hypothetical costs even outside the support of `G`. Entrant operating
profit is the sum over destinations; each market profit and the sum are `G`-integrable,
and free entry requires `∫ ∑ₙ πₙᵢ(c) dG(c) = f_E`.

The explicit finite-country, measurable-set, nonnegativity, integrability, nonnegative-price,
and hypothetical-cost conventions specify the domains of the page's formulas and decisions.
Source: M. J. Melitz and S. J. Redding, *Heterogeneous firms and trade*, Handbook of
International Economics, vol. 4 (2014), pp. 1–54, §8, equations (26)–(27),
https://doi.org/10.1016/B978-0-444-54314-1.00001-X.
This is the survey chapter's restatement of the model of Melitz and Ottaviano (2008),
https://doi.org/10.1111/j.1467-937X.2007.00463.x. -/
def_wanted melitzOttavianoModel
    (Country Variety : Type*) [Fintype Country] [Nonempty Country] [MeasurableSpace Variety] :
    {m : ModelData Country Variety // ModelConditions m}

end MathlibExt.Economics.MelitzOttavianoModelWanted
