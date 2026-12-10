/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Order.Filter.Extr

@[expose] public noncomputable section

namespace WantedExt.Economics.TaskBasedEconomy

open MeasureTheory
open scoped BigOperators ENNReal

structure Parameters (Z : Type*) where
  population : Z → ℝ
  taskWeight : Z → ℝ
  automation : Z → ℝ
  productivity : Z → ℝ
  technology : ℝ
  depreciation : ℝ
  shockRate : ℝ
  discountRate : ℝ
  riskAversion : ℝ

structure HouseholdPolicy where
  assets : ℝ → ℝ
  consumption : ℝ → ℝ

structure State (Z : Type*) where
  interest : ℝ
  capital : ℝ
  wage : Z → ℝ
  policy : Z → HouseholdPolicy

def capitalShare (Z : Type*) [Fintype Z] (P : Parameters Z) : ℝ :=
  ∑ z, P.automation z * P.taskWeight z

def output (Z : Type*) [Fintype Z] (P : Parameters Z) (K : ℝ) : ℝ :=
  P.technology * K ^ capitalShare Z P *
    ∏ z, (P.productivity z * P.population z) ^
      ((1 - P.automation z) * P.taskWeight z)

def effectiveWealth (w r : ℝ) (q : HouseholdPolicy) (t : ℝ) : ℝ :=
  q.assets t + w / r

def ageDensity (p t : ℝ) : ℝ := p * Real.exp (-p * t)

def wageBill (Z : Type*) [Fintype Z] (P : Parameters Z) (S : State Z) : ℝ :=
  ∑ z, S.wage z * P.population z

def netCapitalShare (Z : Type*) [Fintype Z] (P : Parameters Z) (S : State Z) : ℝ :=
  S.interest * S.capital / (S.interest * S.capital + wageBill Z P S)

def flowUtility (σ c : ℝ) : EReal :=
  if c = 0 then if σ < 1 then 0 else ⊥
  else if σ = 1 then (Real.log c : EReal)
  else (c ^ (1 - σ) / (1 - σ) : ℝ)

def discountedFlowUtility (ρ σ : ℝ) (c : ℝ → ℝ) (t : ℝ) : EReal :=
  (Real.exp (-ρ * t) : EReal) * flowUtility σ (c t)

def utilityParts (ρ σ : ℝ) (c : ℝ → ℝ) : ℝ≥0∞ × ℝ≥0∞ :=
  (∫⁻ t in Set.Ici (0 : ℝ), (discountedFlowUtility ρ σ c t).toENNReal,
   ∫⁻ t in Set.Ici (0 : ℝ), (-discountedFlowUtility ρ σ c t).toENNReal)

def lifetimeUtility (ρ σ : ℝ) (c : ℝ → ℝ) : EReal :=
  ((utilityParts ρ σ c).1 : EReal) - ((utilityParts ρ σ c).2 : EReal)

structure FeasiblePolicy (w r ρ σ : ℝ) (q : HouseholdPolicy) : Prop where
  initialAssets : q.assets 0 = 0
  locallyAbsolutelyContinuous : ∀ T : ℝ, 0 ≤ T →
    AbsolutelyContinuousOnInterval q.assets 0 T
  measurableConsumption : AEMeasurable q.consumption (volume.restrict (Set.Ici 0))
  nonnegativeConsumption : ∀ t : ℝ, 0 ≤ t → 0 ≤ q.consumption t
  borrowingLimit : ∀ t : ℝ, 0 ≤ t → -w / r ≤ q.assets t
  budget : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
    HasDerivAt q.assets (w + r * q.assets t - q.consumption t) t
  utilityWellDefined : (utilityParts ρ σ q.consumption).1 ≠ ∞ ∨
    (utilityParts ρ σ q.consumption).2 ≠ ∞

structure ValidParameters (Z : Type*) [Fintype Z] (P : Parameters Z) : Prop where
  populationPositive : ∀ z, 0 < P.population z
  unitPopulation : ∑ z, P.population z = 1
  taskWeightPositive : ∀ z, 0 < P.taskWeight z
  unitTaskWeight : ∑ z, P.taskWeight z = 1
  automationRange : ∀ z, 0 ≤ P.automation z ∧ P.automation z < 1
  capitalShareRange : 0 < capitalShare Z P ∧ capitalShare Z P < 1
  depreciationNonnegative : 0 ≤ P.depreciation
  shockRatePositive : 0 < P.shockRate
  discountRatePositive : 0 < P.discountRate
  riskAversionPositive : 0 < P.riskAversion

structure IsSteadyState (Z : Type*) [Fintype Z] (P : Parameters Z) (S : State Z) : Prop where
  interestPositive : 0 < S.interest
  capitalPositive : 0 < S.capital
  wagePricing : ∀ z, S.wage z =
    (1 - P.automation z) * P.taskWeight z * output Z P S.capital / P.population z
  capitalPricing : S.interest + P.depreciation =
    capitalShare Z P * output Z P S.capital / S.capital
  feasiblePolicies : ∀ z,
    FeasiblePolicy (S.wage z) S.interest P.discountRate P.riskAversion (S.policy z)
  optimalPolicies : ∀ z,
    IsMaxOn (fun q : HouseholdPolicy =>
      lifetimeUtility P.discountRate P.riskAversion q.consumption)
      {q | FeasiblePolicy (S.wage z) S.interest P.discountRate P.riskAversion q}
      (S.policy z)
  integrableAssets : ∀ z, IntegrableOn
    (fun t => (S.policy z).assets t * ageDensity P.shockRate t) (Set.Ici 0)
  capitalClearing : S.capital = ∑ z, P.population z *
    ∫ t in Set.Ici (0 : ℝ), (S.policy z).assets t * ageDensity P.shockRate t

/-- **Task-based economy with dissipation shocks.** The economy consists of the shock rule
`a ↦ (a, 0)` (wealth consumed, assets after the shock) and the steady-state correspondence:
`S` belongs to the correspondence at `P` exactly when `ValidParameters Z P` and
`IsSteadyState Z P S` hold. This defines the correspondence without requiring it to be nonempty.

Skill types are finite, their positive population shares sum to one, and each household supplies
one unit of labor, earning `w`. Positive task weights sum to one, automation lies in `[0, 1)`,
`α = ∑ z, α_z η_z ∈ (0, 1)`, `δ ≥ 0`, and `p, ρ, σ > 0`; `ρ` is the effective discount rate
including the shock rate. Production is `Y = A K^α ∏ z, (ψ_z ℓ_z)^((1 - α_z) η_z)`.
`A` and `ψ_z` are real parameters and powers use `Real.rpow`.

A feasible intershock policy has nonnegative measurable consumption, assets absolutely
continuous on every `[0, T]`, `a(0) = 0`, `a ≥ -w/r`, and `a' = w + r a - c` almost everywhere.
Effective wealth is `x = a + w/r`. Its objective is the extended integral of
`exp(-ρ t) uσ(c(t))` on `[0, ∞)`, with `uσ(c) = c^(1-σ)/(1-σ)` for `σ ≠ 1` and `log c`
for `σ = 1`. At zero consumption the utility is `0` for `σ < 1` and `-∞` otherwise.
The integral is its positive-part integral minus its negative-part integral; admissibility
excludes only the undefined case where both are infinite. Infinite utility values are retained.

A steady state has `r, K > 0`, `w_z = (1-α_z) η_z Y/ℓ_z`, `r+δ = α Y/K`, feasible policies
maximizing this objective over all feasible alternatives, and
`K = ∑ z, ℓ_z ∫₀∞ a_z(t) p exp(-p t) dt`, with integrable clearing integrands.
These are the same policies in optimality and clearing. Shocks are represented by the reset
rule and the age density `p exp(-p t)`, where `t` is time since the latest shock.
The wage bill is `∑ z, w_z ℓ_z` and the net capital share is `r K/(r K + ∑ z, w_z ℓ_z)`.

Source: B. Moll, L. Rachel and P. Restrepo, “Uneven growth: automation's impact on income and
wealth inequality”, Econometrica 90(6):2645–2683 (2022), Section 2.1, equations (1), (2), and
Definition 1; the wage bill and the net capital share are from Section 2.2 (Proposition 1 and
the paragraph after it). This definition takes (2) as the production function, without its task
derivation.
https://doi.org/10.3982/ECTA19417 ; https://discovery.ucl.ac.uk/id/eprint/10160452/ -/
def_wanted taskBasedEconomyWithDissipationShocks (Z : Type*) [Fintype Z] :
    {economy : (ℝ → ℝ × ℝ) × (Parameters Z → Set (State Z)) //
      (∀ a : ℝ, economy.1 a = (a, 0)) ∧
      ∀ (P : Parameters Z) (S : State Z),
        S ∈ economy.2 P ↔ ValidParameters Z P ∧ IsSteadyState Z P S}

end WantedExt.Economics.TaskBasedEconomy
