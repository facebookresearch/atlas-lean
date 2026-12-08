/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
@[expose] public noncomputable section

namespace WantedExt.Economics.TaskBasedProductionWanted

open MeasureTheory

/-- The separately specified task-technology normalization. -/
def taskNormalization (ζ η ψ : ℝ) : ℝ :=
  if ζ = 1 then ψ ^ η * (1 - η) ^ (η - 1) * η ^ (-η) else 1

/-- Final-good aggregation on positive task outputs, with the logarithmic branch at `σ = 1`.
The relevant integrand must be interval integrable; the nonunit powered integral is positive.
Outside this domain the value is `none`. -/
def finalGoodFormula (N B σ : ℝ) (y : ℝ → ℝ) : Option ℝ := by
  classical
  exact if ∀ i ∈ Set.Icc (N - 1) N, 0 < y i then
    if σ = 1 then
      if IntervalIntegrable (fun i => Real.log (y i)) volume (N - 1) N then
        some (B * Real.exp (∫ i in (N - 1)..N, Real.log (y i)))
      else none
    else
      if IntervalIntegrable (fun i => y i ^ ((σ - 1) / σ)) volume (N - 1) N ∧
          0 < (∫ i in (N - 1)..N, y i ^ ((σ - 1) / σ)) then
        some (B * (∫ i in (N - 1)..N, y i ^ ((σ - 1) / σ)) ^ (σ / (σ - 1)))
      else none
  else none

/-- Task production on positive intermediate and effective-factor inputs and nonnegative
capital and labor. Capital must vanish above `I`. At `ζ = 1` the separately specified
Cobb–Douglas branch uses unscaled inputs. Outside this domain the value is `none`. -/
def taskProductionFormula (N I ζ η ψ : ℝ) (γ : ℝ → ℝ)
    (i q k l : ℝ) : Option ℝ := by
  classical
  let factor := k + γ i * l
  exact if i ∈ Set.Icc (N - 1) N ∧ 0 < q ∧ 0 ≤ k ∧ 0 ≤ l ∧
      (i ≤ I ∨ k = 0) ∧ 0 < factor then
    some (if ζ = 1 then
      taskNormalization ζ η ψ * q ^ η * factor ^ (1 - η)
    else
      taskNormalization ζ η ψ *
        (η ^ (1 / ζ) * q ^ ((ζ - 1) / ζ) +
          (1 - η) ^ (1 / ζ) * factor ^ ((ζ - 1) / ζ)) ^ (ζ / (ζ - 1)))
  else none

/-- Household utility on positive consumption and nonnegative labor, including log utility
at `θ = 1`. Outside this domain the value is `none`. -/
def householdUtilityFormula (θ : ℝ) (ν : ℝ → ℝ) (C L : ℝ) : Option ℝ :=
  if 0 < C ∧ 0 ≤ L then
    some (if θ = 1 then Real.log C - ν L
      else ((C * Real.exp (-ν L)) ^ (1 - θ) - 1) / (1 - θ))
  else none

/-- Admissible parameters and labor disutility for the static task model. The requirements
`ψ > 0` and `K ≥ 0` are physical-domain conventions; `θ ≠ 0` makes the curvature denominator
nonzero. Derivatives at zero are taken within nonnegative labor. -/
structure TaskBasedProductionAssumptions (N I B σ ζ η ψ θ K : ℝ) (γ ν : ℝ → ℝ) : Prop where
  productivity_pos : 0 < B
  finalElasticity_pos : 0 < σ
  taskElasticity_pos : 0 < ζ
  share_mem : η ∈ Set.Ioo 0 1
  intermediateCost_pos : 0 < ψ
  frontier_mem : I ∈ Set.Icc (N - 1) N
  capital_nonneg : 0 ≤ K
  curvatureParameter_ne_zero : θ ≠ 0
  laborProductivity_strictMono : StrictMono γ
  disutility_contDiffOn : ContDiffOn ℝ 1 ν (Set.Ici 0)
  disutility_hasDerivWithinAt : ∀ L ∈ Set.Ici 0,
    HasDerivWithinAt ν (derivWithin ν (Set.Ici 0) L) (Set.Ici 0) L
  disutility_hasSecondDerivWithinAt : ∀ L ∈ Set.Ici 0,
    HasDerivWithinAt (derivWithin ν (Set.Ici 0))
      (derivWithin (derivWithin ν (Set.Ici 0)) (Set.Ici 0) L) (Set.Ici 0) L
  disutility_monotoneOn : MonotoneOn ν (Set.Ici 0)
  disutility_convexOn : ConvexOn ℝ (Set.Ici 0) ν
  disutility_curvature : ∀ L ∈ Set.Ici 0,
    0 < derivWithin (derivWithin ν (Set.Ici 0)) (Set.Ici 0) L +
      (θ - 1) * (derivWithin ν (Set.Ici 0) L) ^ 2 / θ

/-- Static task technology and household utility, carrying the admissibility assumptions
as well as the formulas. The moving domain specifies replacement of lower tasks as `n` rises. -/
structure TaskBasedProduction (N I B σ ζ η ψ θ K : ℝ) (γ ν : ℝ → ℝ)
    extends TaskBasedProductionAssumptions N I B σ ζ η ψ θ K γ ν where
  taskDomain : ℝ → Set ℝ
  taskDomain_eq : ∀ n, taskDomain n = Set.Icc (n - 1) n
  finalOutput : (ℝ → ℝ) → Option ℝ
  finalOutput_eq : ∀ y, finalOutput y = finalGoodFormula N B σ y
  taskOutput : ℝ → ℝ → ℝ → ℝ → Option ℝ
  taskOutput_eq : ∀ i q k l, taskOutput i q k l = taskProductionFormula N I ζ η ψ γ i q k l
  normalization : ℝ
  normalization_eq : normalization = taskNormalization ζ η ψ
  intermediateRequirement : ℝ → ℝ
  intermediateRequirement_eq : ∀ q, 0 ≤ q → intermediateRequirement q = ψ * q
  intermediatePrice : ℝ
  intermediatePrice_eq : intermediatePrice = ψ
  utility : ℝ → ℝ → Option ℝ
  utility_eq : ∀ C L, utility C L = householdUtilityFormula θ ν C L
  capitalStock : ℝ
  capitalStock_eq : capitalStock = K

/-- Specify the static task-based production model of D. Acemoglu and P. Restrepo,
"The race between man and machine: implications of technology for growth, factor shares,
and employment", American Economic Review 108(6):1488–1542 (2018), Section I.A,
equations (1)–(4) and Assumption 1, https://doi.org/10.1257/aer.20160696.

The resulting object carries all parameter and disutility assumptions. Its moving task domain
is `[n - 1, n]`, and capital is permitted only at or below the current frontier `I`.
Labor productivity is strictly increasing on all real task indices, covering every new task;
no positivity assumption on `γ` is imposed. Increasing disutility means nondecreasing on
`[0, ∞)`. Continuous first differentiability, actual first and second within-domain derivative
existence, convexity and the stated strict curvature inequality are required there.

The intermediate cost `ψ` is positive and the exogenous stock `K` is nonnegative by
physical-domain convention. The curvature parameter is nonzero, without an additional sign
restriction. Analytic formulas use positive task outputs, intermediate and effective-factor
inputs, positive consumption, and nonnegative capital and labor. The relevant final-output
integrand is interval integrable, with a positive powered integral in the nonunit case.
Zero task inputs and other excluded inputs return `none`; no boundary extension is asserted.

At `σ = 1` final output is `B * exp (∫ log y)`, and at `θ = 1` utility is `log C - ν L`.
At `ζ = 1` task output is specified directly as `B̄(1) * q^η * (k + γ(i)l)^(1-η)` with
the separately stated normalization. No additional input-share scaling is applied and no
continuity in `ζ` is asserted: the literal positive-input limit of the displayed weighted CES
expression instead contains `(q/η)^η * ((k + γ(i)l)/(1-η))^(1-η)` before normalization.
This declaration records model data, without an equilibrium or comparative-statics claim. -/
def_wanted task_based_production (N I B σ ζ η ψ θ K : ℝ) (γ ν : ℝ → ℝ)
    (h : TaskBasedProductionAssumptions N I B σ ζ η ψ θ K γ ν) :
    TaskBasedProduction N I B σ ζ η ψ θ K γ ν

end WantedExt.Economics.TaskBasedProductionWanted
