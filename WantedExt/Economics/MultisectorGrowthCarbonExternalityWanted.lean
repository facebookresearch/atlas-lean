/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

@[expose] public section

namespace WantedExt.Economics.MultisectorGrowthCarbonExternalityWanted

open MeasureTheory
open scoped BigOperators

/-- Sector `0` produces the final good; `i : Fin I` labels energy sector `i.val + 1`.
The carbon law acts on an emissions history, separately in each state. -/
structure Primitives (Ω : Type*) (I : ℕ) where
  beta : ℝ
  delta : ℝ
  utility : ℝ → ℝ
  finalProduction : ℕ → Ω → ℝ → ℝ → (Fin I → ℝ) → ℝ → ℝ
  energyProduction : Fin I → ℕ → Ω → ℝ → ℝ → (Fin I → ℝ) → ℝ → ℝ
  carbon : (ℤ → ℝ) → ℕ → Ω → ℝ
  firstClean : ℕ
  industrialAge : ℕ
  preindustrial : ℝ
  decay : ℕ → ℝ
  gamma : ℕ → Ω → ℝ
  undamagedProduction : ℕ → Ω → ℝ → ℝ → (Fin I → ℝ) → ℝ
  labour : ℕ → Ω → ℝ
  initialCapital : Ω → ℝ
  initialReserve : Fin I → Ω → ℝ
  energyHistory : ℤ → Fin I → Ω → ℝ

/-- Quantities and sector allocations; integer energy dates retain the pre-zero history. -/
structure Allocation (Ω : Type*) (I : ℕ) where
  consumption : ℕ → Ω → ℝ
  capital : ℕ → Ω → ℝ
  output : ℕ → Ω → ℝ
  carbonStock : ℕ → Ω → ℝ
  sectorCapital : ℕ → Fin (I + 1) → Ω → ℝ
  sectorLabour : ℕ → Fin (I + 1) → Ω → ℝ
  energyInput : ℕ → Fin (I + 1) → Fin I → Ω → ℝ
  energy : ℤ → Fin I → Ω → ℝ
  reserve : ℕ → Fin I → Ω → ℝ

/-- One unit of dirty energy emits one unit of carbon; clean energy emits none. -/
def fossilEmissions (Ω : Type*) (I : ℕ) (P : Primitives Ω I)
    (a : Allocation Ω I) (s : ℤ) (ω : Ω) : ℝ :=
  ∑ i : Fin I, if i.val + 1 < P.firstClean then a.energy s i ω else 0

/-- Feasibility for the planner, with fixed endowments, initial stocks and history. -/
structure Feasible (Ω : Type*) (I : ℕ) [mΩ : MeasurableSpace Ω]
    (P : Primitives Ω I) (ℱ : Filtration ℕ mΩ) (a : Allocation Ω I) : Prop where
  adapted : ∀ t, StronglyMeasurable[ℱ t] (fun ω =>
    (a.consumption t ω, a.capital t ω, a.output t ω, a.carbonStock t ω,
      a.sectorCapital t · ω, a.sectorLabour t · ω, a.energyInput t · · ω,
      a.energy (t : ℤ) · ω, a.reserve t · ω, P.labour t ω))
  consumption_pos : ∀ t ω, 0 < a.consumption t ω
  capital_nonneg : ∀ t ω, 0 ≤ a.capital t ω
  labour_nonneg : ∀ t ω, 0 ≤ P.labour t ω
  allocation_nonneg : ∀ t s ω,
    0 ≤ a.sectorCapital t s ω ∧ 0 ≤ a.sectorLabour t s ω ∧
      ∀ i, 0 ≤ a.energyInput t s i ω
  final_output : ∀ t ω, a.output t ω =
    P.finalProduction t ω (a.sectorCapital t 0 ω) (a.sectorLabour t 0 ω)
      (a.energyInput t 0 · ω) (a.carbonStock t ω)
  accumulation : ∀ t ω, a.consumption t ω + a.capital (t + 1) ω =
    a.output t ω + (1 - P.delta) * a.capital t ω
  energy_output : ∀ (t : ℕ) i ω,
    a.energy (t : ℤ) i ω = P.energyProduction i t ω
      (a.sectorCapital t i.succ ω) (a.sectorLabour t i.succ ω)
      (a.energyInput t i.succ · ω) (a.reserve t i ω) ∧
    0 ≤ a.energy (t : ℤ) i ω
  depletion : ∀ t i ω,
    a.reserve (t + 1) i ω = a.reserve t i ω - a.energy (t : ℤ) i ω
  reserve_nonneg : ∀ t i ω, 0 ≤ a.reserve t i ω
  capital_allocation : ∀ t ω, ∑ s : Fin (I + 1), a.sectorCapital t s ω = a.capital t ω
  labour_allocation : ∀ t ω, ∑ s : Fin (I + 1), a.sectorLabour t s ω = P.labour t ω
  energy_allocation : ∀ (t : ℕ) i ω,
    a.energy (t : ℤ) i ω = ∑ s : Fin (I + 1), a.energyInput t s i ω
  carbon_stock : ∀ t ω,
    a.carbonStock t ω = P.carbon (fun s => fossilEmissions Ω I P a s ω) t ω
  initial_capital : ∀ ω, a.capital 0 ω = P.initialCapital ω
  initial_reserve : ∀ i ω, a.reserve 0 i ω = P.initialReserve i ω
  history : ∀ s : ℤ, s < 0 → ∀ i ω, a.energy s i ω = P.energyHistory s i ω

/-- Conditions ensuring the discounted utility objective is a finite expectation. -/
def UtilityDefined (Ω : Type*) (I : ℕ) [MeasurableSpace Ω]
    (P : Primitives Ω I) (μ : Measure Ω) (a : Allocation Ω I) : Prop :=
  (∀ᵐ ω ∂μ, Summable (fun t : ℕ => P.beta ^ t * P.utility (a.consumption t ω))) ∧
  Integrable (fun ω => ∑' t : ℕ, P.beta ^ t * P.utility (a.consumption t ω)) μ

/-- Optimality is comparison of conditional expected lifetime utility over feasible allocations. -/
noncomputable def PlannerSolution (Ω : Type*) (I : ℕ) [mΩ : MeasurableSpace Ω]
    (P : Primitives Ω I) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    (a : Allocation Ω I) : Prop :=
  Feasible Ω I P ℱ a ∧ UtilityDefined Ω I P μ a ∧
    ∀ b : Allocation Ω I, Feasible Ω I P ℱ b → UtilityDefined Ω I P μ b →
      ∀ᵐ ω ∂μ,
        (μ[fun η => ∑' t : ℕ, P.beta ^ t * P.utility (b.consumption t η) | ℱ 0]) ω ≤
        (μ[fun η => ∑' t : ℕ, P.beta ^ t * P.utility (a.consumption t η) | ℱ 0]) ω

/-- Partial derivative of final production with respect to atmospheric carbon. -/
noncomputable def outputCarbonDerivative (Ω : Type*) (I : ℕ)
    (P : Primitives Ω I) (a : Allocation Ω I) (t : ℕ) (ω : Ω) : ℝ :=
  deriv (P.finalProduction t ω (a.sectorCapital t 0 ω) (a.sectorLabour t 0 ω)
    (a.energyInput t 0 · ω)) (a.carbonStock t ω)

/-- Vary only one energy output at date `t`, holding all other emissions fixed. -/
def perturbedEmissions (Ω : Type*) (I : ℕ) (P : Primitives Ω I)
    (a : Allocation Ω I) (t : ℕ) (i : Fin I) (ω : Ω) (e : ℝ) (s : ℤ) : ℝ :=
  fossilEmissions Ω I P a s ω +
    if s = (t : ℤ) ∧ i.val + 1 < P.firstClean then e - a.energy (t : ℤ) i ω else 0

/-- Carbon response at `t + j` to the energy output of source `i` at date `t`. -/
noncomputable def carbonResponse (Ω : Type*) (I : ℕ) (P : Primitives Ω I)
    (a : Allocation Ω I) (t j : ℕ) (i : Fin I) (ω : Ω) : ℝ :=
  deriv (fun e => P.carbon (perturbedEmissions Ω I P a t i ω e) (t + j) ω)
    (a.energy (t : ℤ) i ω)

/-- Discounted marginal output loss before applying the externality's minus sign. -/
noncomputable def marginalTerm (Ω : Type*) (I : ℕ) (P : Primitives Ω I)
    (a : Allocation Ω I) (t j : ℕ) (i : Fin I) (ω : Ω) : ℝ :=
  P.beta ^ j * (deriv P.utility (a.consumption (t + j) ω) /
    deriv P.utility (a.consumption t ω)) * outputCarbonDerivative Ω I P a (t + j) ω *
    carbonResponse Ω I P a t j i ω

/-- The marginal damage, in time-`t` final-good units, common to all dirty sources,
along a solution of the multisector planner's problem. Log utility, exponential
output damages and the linear carbon cycle are imposed by `hlog`, `hexponential`
and `hcycle`; the latter is specified on every history so its marginal response
is an actual derivative, rather than an independently assumed sensitivity.

There are finitely many energy types, at least one of them dirty, with the final sector numbered
zero.
Information is a filtration on a probability space. Consumption is strictly
positive, choices are adapted, initial stocks and pre-zero history are fixed,
and the planner compares allocations with summable, integrable lifetime utility.
The marginal series is likewise summable almost surely and integrable; conditional
expectations and the nonnegative-damage convention are stated almost surely.
No strict positivity is asserted without a strict expected loss. Integer dates
in the carbon history prevent truncation of negative dates. The coefficient
`gamma` may depend on date and state; it is held fixed in the carbon partial derivative.

Source: M. Golosov, J. Hassler, P. Krusell and A. Tsyvinski,
"Optimal taxes on fossil fuel in general equilibrium", NBER Working Paper 17348
(August 2011), Sections 2.1 (equations (1)–(4)), 2.2 (Assumptions 1–3 and equation (5))
and 2.3 (equations (7)–(9)). Published in Econometrica 82(1):41–88 (2014),
https://doi.org/10.3982/ECTA10217. Correspondence with the published article
has not been assessed. -/
public theorem_wanted multisector_growth_carbon_externality
    (Ω : Type*) (I : ℕ) [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (P : Primitives Ω I) (a : Allocation Ω I)
    (hfinite : 0 < I)
    (hdiscount : 0 < P.beta ∧ P.beta < 1)
    (hdepreciation : 0 ≤ P.delta ∧ P.delta ≤ 1)
    (hsectors : 2 ≤ P.firstClean ∧ P.firstClean ≤ I + 1)
    (hlog : ∀ c : ℝ, 0 < c → P.utility c = Real.log c)
    (hexponential : ∀ t ω K N E S,
      P.finalProduction t ω K N E S =
        Real.exp (-P.gamma t ω * (S - P.preindustrial)) *
          P.undamagedProduction t ω K N E)
    (hdecay : ∀ s, 0 ≤ P.decay s ∧ P.decay s ≤ 1)
    (hcycle : ∀ (e : ℤ → ℝ) t ω,
      P.carbon e t ω - P.preindustrial =
        ∑ s ∈ Finset.range (t + P.industrialAge + 1),
          (1 - P.decay s) * e ((t : ℤ) - (s : ℤ)))
    (hprehistory : ∀ s : ℤ, s < -(P.industrialAge : ℤ) → ∀ ω,
      (∑ i : Fin I, if i.val + 1 < P.firstClean then P.energyHistory s i ω else 0) = 0)
    (hplanner : PlannerSolution Ω I P ℱ μ a)
    (hsummable : ∀ t i, i.val + 1 < P.firstClean →
      ∀ᵐ ω ∂μ, Summable (fun j : ℕ => marginalTerm Ω I P a t j i ω))
    (hintegrable : ∀ t i, i.val + 1 < P.firstClean →
      Integrable (fun ω => ∑' j : ℕ, marginalTerm Ω I P a t j i ω) μ) :
    ∃ Λ : ℕ → Ω → ℝ,
      (∀ t i, i.val + 1 < P.firstClean →
        ∀ᵐ ω ∂μ, Λ t ω =
          -(μ[fun η => ∑' j : ℕ, marginalTerm Ω I P a t j i η | ℱ t]) ω) ∧
      (∀ t j i k, i.val + 1 < P.firstClean → k.val + 1 < P.firstClean →
        ∀ ω, carbonResponse Ω I P a t j i ω = carbonResponse Ω I P a t j k ω) ∧
      (∀ t, (∀ j, ∀ᵐ ω ∂μ, outputCarbonDerivative Ω I P a (t + j) ω ≤ 0) →
        ∀ᵐ ω ∂μ, 0 ≤ Λ t ω)

end WantedExt.Economics.MultisectorGrowthCarbonExternalityWanted
