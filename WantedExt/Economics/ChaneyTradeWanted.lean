/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Pareto

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace WantedExt.Economics.ChaneyTradeWanted

structure ModelData (N H : ℕ) where
  population : Fin N → ℝ
  wage : Fin N → ℝ
  share₀ : ℝ
  share : Fin H → ℝ
  elasticity : Fin H → ℝ
  shape : Fin H → ℝ
  iceberg : Fin H → Fin N → Fin N → ℝ
  fixedCost : Fin H → Fin N → Fin N → ℝ
  entryScale : Fin H → ℝ
  entrantMass : Fin H → Fin N → ℝ
  priceIndex : Fin H → Fin N → ℝ
  cutoff : Fin H → Fin N → Fin N → ℝ
  Exports : Fin H → Fin N → Fin N → ℝ → Prop
  homogeneousProduction : Fin N → ℝ → ℝ
  homogeneousLabor : Fin N → ℝ
  homogeneousOutput : Fin N → ℝ
  homogeneousPrice : Fin N → ℝ
  homogeneousIceberg : Fin N → Fin N → ℝ
  workerShares : Fin N → ℝ
  totalShares : ℝ
  totalProfit : ℝ
  dividend : ℝ
  income : Fin N → ℝ
  worldOutput : ℝ
  utility : Fin N → ℝ → (Fin H → Fin N × ℝ → ℝ) → ℝ

noncomputable def price (N H : ℕ) (d : ModelData N H)
    (h : Fin H) (i j : Fin N) (φ : ℝ) : ℝ :=
  d.elasticity h / (d.elasticity h - 1) * d.wage i * d.iceberg h i j / φ

noncomputable def demand (N H : ℕ) (d : ModelData N H)
    (h : Fin H) (j : Fin N) (p : ℝ) : ℝ :=
  d.share h * d.income j * d.priceIndex h j ^ (d.elasticity h - 1) *
    p ^ (-d.elasticity h)

noncomputable def cost (N H : ℕ) (d : ModelData N H)
    (h : Fin H) (i j : Fin N) (φ q : ℝ) : ℝ :=
  d.wage i * d.iceberg h i j * q / φ + d.fixedCost h i j

noncomputable def profit (N H : ℕ) (d : ModelData N H)
    (h : Fin H) (i j : Fin N) (φ : ℝ) : ℝ :=
  price N H d h i j φ * demand N H d h j (price N H d h i j φ) -
    cost N H d h i j φ (demand N H d h j (price N H d h i j φ))

noncomputable def varietyMeasure (N H : ℕ) (d : ModelData N H)
    (h : Fin H) : Measure (Fin N × ℝ) :=
  ∑ i, ENNReal.ofReal (d.entrantMass h i) •
    (Measure.dirac i).prod (paretoMeasure 1 (d.shape h))

def availableVarieties (N H : ℕ) (d : ModelData N H)
    (h : Fin H) (j : Fin N) : Set (Fin N × ℝ) :=
  {ω | 1 ≤ ω.2 ∧ d.cutoff h ω.1 j ≤ ω.2}

def countrySectorConditions (N H : ℕ) (d : ModelData N H) : Prop :=
  0 < N ∧ 1 < H ∧ (∀ n, 0 < d.population n) ∧ (∀ n, 0 < d.wage n) ∧
    0 < d.share₀ ∧ (∀ h, 0 < d.share h) ∧
    d.share₀ + ∑ h, d.share h = 1 ∧ (∀ h, 1 < d.elasticity h)

def preferenceConditions (N H : ℕ) (d : ModelData N H) : Prop :=
  ∀ (j : Fin N) (q₀ : ℝ) (q : Fin H → Fin N × ℝ → ℝ), 0 ≤ q₀ →
    (∀ h ω, ω ∈ availableVarieties N H d h j → 0 ≤ q h ω) →
    (∀ h, IntegrableOn (fun ω => q h ω ^ ((d.elasticity h - 1) / d.elasticity h))
      (availableVarieties N H d h j) (varietyMeasure N H d h)) →
    d.utility j q₀ q = q₀ ^ d.share₀ *
      ∏ h, (∫ ω in availableVarieties N H d h j,
        q h ω ^ ((d.elasticity h - 1) / d.elasticity h) ∂varietyMeasure N H d h) ^
        (d.elasticity h / (d.elasticity h - 1) * d.share h)

def homogeneousConditions (N H : ℕ) (d : ModelData N H) : Prop :=
  (∀ n l, 0 ≤ l → d.homogeneousProduction n l = d.wage n * l) ∧
    (∀ n, d.homogeneousPrice n = 1) ∧ (∀ i j, d.homogeneousIceberg i j = 1) ∧
    (∀ n, 0 < d.homogeneousLabor n ∧ d.homogeneousLabor n ≤ d.population n ∧
      d.homogeneousOutput n = d.homogeneousProduction n (d.homogeneousLabor n))

def barrierConditions (N H : ℕ) (d : ModelData N H) : Prop :=
  (∀ h i, d.iceberg h i i = 1) ∧
    (∀ h i j, i ≠ j → 1 < d.iceberg h i j) ∧
    (∀ h i j k, d.iceberg h i k ≤ d.iceberg h i j * d.iceberg h j k) ∧
    (∀ h i j, 0 < d.fixedCost h i j)

def firmConditions (N H : ℕ) (d : ModelData N H) : Prop :=
  (∀ h, d.elasticity h - 1 < d.shape h) ∧
    (∀ h φ, 1 ≤ φ → cdf (paretoMeasure 1 (d.shape h)) φ = 1 - φ ^ (-d.shape h)) ∧
    (∀ h j, 0 < d.priceIndex h j ∧
      IntegrableOn (fun ω => price N H d h ω.1 j ω.2 ^ (1 - d.elasticity h))
        (availableVarieties N H d h j) (varietyMeasure N H d h) ∧
      d.priceIndex h j ^ (1 - d.elasticity h) =
        ∫ ω in availableVarieties N H d h j,
          price N H d h ω.1 j ω.2 ^ (1 - d.elasticity h) ∂varietyMeasure N H d h)

def fundConditions (N H : ℕ) (d : ModelData N H) : Prop :=
  (∀ h, 0 < d.entryScale h) ∧
    (∀ h n, d.entrantMass h n = d.entryScale h * (d.wage n * d.population n)) ∧
    (∀ n, d.workerShares n = d.wage n) ∧
    d.totalShares = ∑ n, d.population n * d.workerShares n ∧
    (∀ h i j, IntegrableOn (profit N H d h i j)
      (Set.Ici (d.cutoff h i j)) (paretoMeasure 1 (d.shape h))) ∧
    d.totalProfit = ∑ h, ∑ i, ∑ j, d.entrantMass h i *
      ∫ φ in Set.Ici (d.cutoff h i j), profit N H d h i j φ
        ∂paretoMeasure 1 (d.shape h) ∧
    d.dividend * d.totalShares = d.totalProfit ∧
    (∀ j, d.income j = d.wage j * d.population j * (1 + d.dividend)) ∧
    d.worldOutput = ∑ j, d.income j

def thresholdConditions (N H : ℕ) (d : ModelData N H) : Prop :=
  ∀ h i j, 1 < d.cutoff h i j ∧ profit N H d h i j (d.cutoff h i j) = 0 ∧
    (∀ φ, 1 ≤ φ →
      (d.Exports h i j φ ↔ 0 ≤ profit N H d h i j φ) ∧
      (d.Exports h i j φ ↔ d.cutoff h i j ≤ φ)) ∧
    0 < (paretoMeasure 1 (d.shape h)) (Set.Ico 1 (d.cutoff h i j))

/-- **Chaney's multi-country model of trade with heterogeneous firms.** The model is the
predicate `IsModel` on supplied data defined exactly by the conjunction of
`countrySectorConditions`, `preferenceConditions`, `homogeneousConditions`,
`barrierConditions`, `firmConditions`, `fundConditions` and `thresholdConditions`.
All economic quantities are real. Countries are `Fin N` with `N > 0`; differentiated
sectors are `Fin H` with `H > 1`, besides homogeneous sector zero. Populations and wages
satisfy `Lₙ > 0` and `wₙ > 0`; expenditure shares satisfy `μ₀ > 0`, `μₕ > 0` and
`μ₀ + ∑ₕ μₕ = 1`, and substitution elasticities satisfy `σₕ > 1`.

For sector `h`, productivity has the scale-one Pareto law `Gₕ` on `[1, ∞)`, with
`Gₕ(φ) = 1 - φ^(-γₕ)` for `φ ≥ 1` and `γₕ > σₕ - 1`. A variety is
`ω = (i, φ)`, its origin and productivity. Potential entrant masses are exogenous:
`Mₕᵢ = κₕ wᵢ Lᵢ` with `κₕ > 0`, possibly differing by sector. The variety measure is
`νₕ = ∑ᵢ Mₕᵢ (δᵢ ⊗ Gₕ)`, and available varieties at destination `j` are
`Ωₕⱼ = {(i, φ) | φ ≥ 1 and φ ≥ φ*ₕᵢⱼ}`, where `φ*ₕᵢⱼ` is the supplied cutoff.
For every destination and every consumption profile with `q₀ ≥ 0`, `qₕ(ω) ≥ 0` on
`Ωₕⱼ` and integrable `qₕ^((σₕ - 1)/σₕ)` there with respect to `νₕ`, utility is
`Uⱼ = q₀^μ₀ ∏ₕ (∫_{Ωₕⱼ} qₕ(ω)^((σₕ - 1)/σₕ) dνₕ)^(σₕ/(σₕ - 1) μₕ)`.
Powers are real powers and integrals are Bochner integrals.

Good zero is the freely traded numeraire: its price is one in every country and its
iceberg shipping factor is one for every country pair. Its production function is
`F₀ₙ(l) = wₙ l` for every `l ≥ 0`. Every country produces it with labor
`0 < homogeneousLabor n ≤ Lₙ` and output `F₀ₙ(homogeneousLabor n)`; its wage is `wₙ`.
Differentiated shipping costs satisfy `τʰᵢᵢ = 1`, `τʰᵢⱼ > 1` for `i ≠ j`, and
`τʰᵢₖ ≤ τʰᵢⱼ τʰⱼₖ` for all `h, i, j, k`. Fixed market costs satisfy `fʰᵢⱼ > 0`
and are paid in units of the numeraire.

The cost of producing and delivering `q` units is `cₕᵢⱼ(φ, q) = wᵢ τʰᵢⱼ q/φ + fʰᵢⱼ`.
Isoelastic demand and markup prices are
`xₕⱼ(p) = μₕ Yⱼ Pₕⱼ^(σₕ - 1) p^(-σₕ)` and
`pₕᵢⱼ(φ) = σₕ/(σₕ - 1) wᵢ τʰᵢⱼ/φ`.
Net profit is
`profitₕᵢⱼ(φ) = pₕᵢⱼ(φ) xₕⱼ(pₕᵢⱼ(φ)) -
(wᵢ τʰᵢⱼ xₕⱼ(pₕᵢⱼ(φ))/φ + fʰᵢⱼ)`.
Price indices satisfy `Pₕⱼ > 0` and
`Pₕⱼ^(1 - σₕ) = ∫_{Ωₕⱼ} pₕᵢⱼ(φ)^(1 - σₕ) dνₕ(i, φ)`,
with an integrable price-index integrand on `Ωₕⱼ`.

Each worker in country `n` owns `workerShares n = wₙ` shares of the global profit fund;
total shares are `S = ∑ₙ Lₙ workerShares n = ∑ₙ Lₙ wₙ`. Each profit integrand is
integrable on `[φ*ₕᵢⱼ, ∞)` with respect to `Gₕ`. The fund collects all firms' profits:
`totalProfit = ∑ₕ ∑ᵢ ∑ⱼ Mₕᵢ ∫_{[φ*ₕᵢⱼ, ∞)} profitₕᵢⱼ(φ) dGₕ(φ)`.
Its dividend per share satisfies `π S = totalProfit`, equivalently
`π = totalProfit / S`, since `S > 0`. National income is `Yⱼ = wⱼ Lⱼ (1 + π)` and
world output is `Y = ∑ⱼ Yⱼ`. No zero-profit free-entry condition is imposed.

For every `h, i, j`, the cutoff satisfies `φ*ₕᵢⱼ > 1` and
`profitₕᵢⱼ(φ*ₕᵢⱼ) = 0`. For every `φ ≥ 1`, a firm serves the destination exactly when
`profitₕᵢⱼ(φ) ≥ 0`, equivalently `φ ≥ φ*ₕᵢⱼ`. Indifferent firms serve the market;
this convention affects a Pareto-null set. The nonparticipating productivities have
positive Pareto measure: `Gₕ([1, φ*ₕᵢⱼ)) > 0`. Positive expenditure shares, fixed costs
and price indices are the nondegenerate source conventions.

Source: T. Chaney, "Distorted Gravity: The Intensive and Extensive Margins of International
Trade", American Economic Review 98(4):1707–1721 (2008),
https://doi.org/10.1257/aer.98.4.1707, Section I, equations (1), (3), technology and footnote 5,
entry and the global fund, and Section II, the threshold assumption after equation (7). -/
def_wanted chaneyTradeModel (N H : ℕ) :
    { IsModel : ModelData N H → Prop // ∀ d, IsModel d ↔
      countrySectorConditions N H d ∧ preferenceConditions N H d ∧
      homogeneousConditions N H d ∧ barrierConditions N H d ∧ firmConditions N H d ∧
      fundConditions N H d ∧ thresholdConditions N H d }

end WantedExt.Economics.ChaneyTradeWanted
