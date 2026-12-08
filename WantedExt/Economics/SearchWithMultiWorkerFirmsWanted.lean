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
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace MathlibExt.Economics.SearchWithMultiWorkerFirmsWanted

/-- Primitives of the continuous-time, risk-neutral search economy. Productivity is drawn
once at entry; the same `z` indexes production throughout the firm's life. Inactive firms
are available without a capacity constraint on entry. -/
structure Economy where
  r : ℝ
  k : ℝ
  δ : ℝ
  s : ℝ
  b : ℝ
  φ : ℝ
  F : ProbabilityMeasure ℝ
  y : ℝ → ℝ → ℝ
  c : ℝ → ℝ
  M : ℝ → ℝ → ℝ
  q : ℝ → ℝ
  discount_nonneg : 0 ≤ r
  entry_cost_nonneg : 0 ≤ k
  destruction_pos : 0 < δ
  separation_pos : 0 < s
  income_pos : 0 < b
  bargaining_share : φ ∈ Ioo 0 1
  productivity_support : (F : Measure ℝ) (Ioi 0) = 1
  production_increasing : ∀ z, 0 < z → StrictMonoOn (fun n => y n z) (Ici 0)
  production_concave : ∀ z, 0 < z → StrictConcaveOn ℝ (Ici 0) (fun n => y n z)
  production_continuous : ∀ z, 0 < z → ContinuousOn (fun n => y n z) (Ici 0)
  production_c1 : ∀ z, 0 < z → ContDiffOn ℝ 1 (fun n => y n z) (Ioi 0)
  productivity_increasing : ∀ n, 0 < n → StrictMonoOn (y n) (Ioi 0)
  production_zero : ∀ z, 0 < z → y 0 z = 0
  marginal_production_limit : ∀ z, 0 < z → ∃ ℓ : ℝ, ℓ < b ∧
    Tendsto (deriv (fun n => y n z)) atTop (𝓝 ℓ)
  cost_increasing : StrictMonoOn c (Ici 0)
  cost_convex : StrictConvexOn ℝ (Ici 0) c
  cost_c1 : ContDiffOn ℝ 1 c (Ici 0)
  marginal_cost_zero : Tendsto (deriv c) (𝓝[>] 0) (𝓝 0)
  marginal_cost_infinity : Tendsto (deriv c) atTop atTop
  matching_nonneg : ∀ u v, 0 ≤ u → 0 ≤ v → 0 ≤ M u v
  matching_pos : ∀ u v, 0 < u → 0 < v → 0 < M u v
  matching_zero_workers : ∀ v, 0 ≤ v → M 0 v = 0
  matching_zero_vacancies : ∀ u, 0 ≤ u → M u 0 = 0
  matching_returns : ∀ a u v, 0 ≤ a → 0 ≤ u → 0 ≤ v →
    M (a * u) (a * v) = a * M u v
  matching_workers : ∀ v, 0 < v → StrictConcaveOn ℝ (Ici 0) (fun u => M u v)
  matching_vacancies : ∀ u, 0 < u → StrictConcaveOn ℝ (Ici 0) (M u)
  matching_rate : ∀ u v, 0 < u → 0 < v → q (v / u) = M u v / v

/-- Candidate paths; the arguments of firm functions are employment, time, productivity.
`g` is a density in employment conditional on productivity, relative to `F`. -/
structure Paths where
  J : ℝ → ℝ → ℝ → ℝ
  V : ℝ → ℝ → ℝ → ℝ
  w : ℝ → ℝ → ℝ → ℝ
  v : ℝ → ℝ → ℝ → ℝ
  g : ℝ → ℝ → ℝ → ℝ
  Vu : ℝ → ℝ
  θ : ℝ → ℝ
  e : ℝ → ℝ

noncomputable section

/-- A firm meets workers at this Poisson rate. -/
def firmMeetingRate (E : Economy) (θ v : ℝ) : ℝ := v * E.q θ

/-- An unemployed worker meets firms at this Poisson rate. -/
def workerMeetingRate (E : Economy) (θ : ℝ) : ℝ := θ * E.q θ

/-- Expected aggregate with respect to positive employment and the productivity draw. -/
def aggregate (E : Economy) (X : Paths) (t : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ z in Ioi 0, (∫ n in Ioi 0, f n z * X.g n t z) ∂(E.F : Measure ℝ)

def employment (E : Economy) (X : Paths) (t : ℝ) : ℝ :=
  aggregate E X t (fun n _ => n)

def unemployment (E : Economy) (X : Paths) (t : ℝ) : ℝ := 1 - employment E X t

def vacancies (E : Economy) (X : Paths) (t : ℝ) : ℝ :=
  aggregate E X t (fun n z => X.v n t z)

/-- Random meetings sample firms in proportion to their vacancies. -/
def expectedSurplus (E : Economy) (X : Paths) (t : ℝ) : ℝ :=
  aggregate E X t (fun n z => X.v n t z * (X.V n t z - X.Vu t)) / vacancies E X t

def entryValue (E : Economy) (X : Paths) (t : ℝ) : ℝ :=
  ∫ z in Ioi 0, X.J 0 t z ∂(E.F : Measure ℝ)

/-- Employment derivatives are right derivatives at zero employment. -/
def Jn (X : Paths) (n t z : ℝ) : ℝ :=
  derivWithin (fun m => X.J m t z) (Ici 0) n

def Vn (X : Paths) (n t z : ℝ) : ℝ :=
  derivWithin (fun m => X.V m t z) (Ici 0) n

def drift (E : Economy) (X : Paths) (n t z : ℝ) : ℝ :=
  firmMeetingRate E (X.θ t) (X.v n t z) - E.s * n

def postingReturn (E : Economy) (X : Paths) (n t z a : ℝ) : ℝ :=
  -E.c a + firmMeetingRate E (X.θ t) a * Jn X n t z

/-- Both stages of a density-weighted integral are integrable. -/
def IntegrableAggregate (E : Economy) (X : Paths) (t : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ z, 0 < z → IntegrableOn (fun n => f n z * X.g n t z) (Ioi 0)) ∧
  IntegrableOn (fun z => ∫ n in Ioi 0, f n z * X.g n t z) (Ioi 0) (E.F : Measure ℝ)

/-- Regularity for the classical density formulation, with positive aggregate vacancies and
unemployment. These explicit conditions make every derivative and expectation well-defined. -/
structure Regularity (E : Economy) (X : Paths) : Prop where
  firm_employment : ∀ n t z, 0 ≤ n → 0 ≤ t → 0 < z →
    DifferentiableWithinAt ℝ (fun m => X.J m t z) (Ici 0) n
  worker_employment : ∀ n t z, 0 ≤ n → 0 ≤ t → 0 < z →
    DifferentiableWithinAt ℝ (fun m => X.V m t z) (Ici 0) n
  firm_time : ∀ n t z, 0 ≤ n → 0 ≤ t → 0 < z →
    DifferentiableWithinAt ℝ (fun τ => X.J n τ z) (Ici 0) t
  worker_time : ∀ n t z, 0 ≤ n → 0 ≤ t → 0 < z →
    DifferentiableWithinAt ℝ (fun τ => X.V n τ z) (Ici 0) t
  unemployed_time : ∀ t, 0 ≤ t → DifferentiableWithinAt ℝ X.Vu (Ici 0) t
  density_time : ∀ n t z, 0 < n → 0 ≤ t → 0 < z →
    DifferentiableWithinAt ℝ (fun τ => X.g n τ z) (Ici 0) t
  flux_employment : ∀ n t z, 0 < n → 0 ≤ t → 0 < z →
    DifferentiableAt ℝ (fun m => drift E X m t z * X.g m t z) n
  density_nonneg : ∀ n t z, 0 ≤ n → 0 ≤ t → 0 < z → 0 ≤ X.g n t z
  vacancy_nonneg : ∀ n t z, 0 ≤ n → 0 ≤ t → 0 < z → 0 ≤ X.v n t z
  entry_nonneg : ∀ t, 0 ≤ t → 0 ≤ X.e t
  density_integrable : ∀ t, 0 ≤ t → IntegrableAggregate E X t (fun _ _ => 1)
  employment_integrable : ∀ t, 0 ≤ t → IntegrableAggregate E X t (fun n _ => n)
  vacancy_integrable : ∀ t, 0 ≤ t → IntegrableAggregate E X t (fun n z => X.v n t z)
  surplus_integrable : ∀ t, 0 ≤ t → IntegrableAggregate E X t
    (fun n z => X.v n t z * (X.V n t z - X.Vu t))
  entry_integrable : ∀ t, 0 ≤ t →
    IntegrableOn (fun z => X.J 0 t z) (Ioi 0) (E.F : Measure ℝ)
  employment_nonneg : ∀ t, 0 ≤ t → 0 ≤ employment E X t
  unemployment_pos : ∀ t, 0 ≤ t → 0 < unemployment E X t
  vacancies_pos : ∀ t, 0 ≤ t → 0 < vacancies E X t

/-- Defining equations of an interior classical dynamic equilibrium. The selected posting
return is the maximum because `optimal_posting` compares it with every nonnegative posting. -/
structure EquilibriumConditions (E : Economy) (X : Paths) : Prop where
  regularity : Regularity E X
  bargaining : ∀ n t z, 0 ≤ n → 0 ≤ t → 0 < z →
    E.φ * Jn X n t z = (1 - E.φ) * (X.V n t z - X.Vu t)
  firm_value : ∀ n t z, 0 ≤ n → 0 ≤ t → 0 < z →
    (E.r + E.δ) * X.J n t z - derivWithin (fun τ => X.J n τ z) (Ici 0) t =
      E.y n z - n * X.w n t z - E.s * n * Jn X n t z +
        postingReturn E X n t z (X.v n t z)
  worker_value : ∀ n t z, 0 ≤ n → 0 ≤ t → 0 < z →
    E.r * X.V n t z - derivWithin (fun τ => X.V n τ z) (Ici 0) t =
      X.w n t z + (E.s + E.δ) * (X.Vu t - X.V n t z) +
        firmMeetingRate E (X.θ t) (X.v n t z) * Vn X n t z - E.s * n * Vn X n t z
  unemployed_value : ∀ t, 0 ≤ t →
    E.r * X.Vu t - derivWithin X.Vu (Ici 0) t =
      E.b + workerMeetingRate E (X.θ t) * expectedSurplus E X t
  optimal_posting : ∀ n t z a, 0 ≤ n → 0 ≤ t → 0 < z → 0 ≤ a →
    postingReturn E X n t z a ≤ postingReturn E X n t z (X.v n t z)
  free_entry : ∀ t, 0 ≤ t → entryValue E X t ≤ E.k
  positive_entry : ∀ t, 0 ≤ t → 0 < X.e t → entryValue E X t = E.k
  density_evolution : ∀ n t z, 0 < n → 0 ≤ t → 0 < z →
    derivWithin (fun τ => X.g n τ z) (Ici 0) t =
      -deriv (fun m => drift E X m t z * X.g m t z) n - E.δ * X.g n t z
  entry_inflow : ∀ t z, 0 ≤ t → 0 < z →
    Tendsto (fun n => drift E X n t z * X.g n t z) (𝓝[>] 0) (𝓝 (X.e t))
  tightness : ∀ t, 0 ≤ t → X.θ t = vacancies E X t / unemployment E X t

/-- Assumption 1, with integrability of its displayed weighted marginal-product integral. -/
def AssumptionOne (E : Economy) : Prop :=
  (∀ z n, 0 < z → 0 < n → IntervalIntegrable
    (fun ν => ν ^ ((1 - E.φ) / E.φ) * deriv (fun m => E.y m z) ν) volume 0 n) ∧
  ∀ z, 0 < z → Tendsto
    (fun n => n ^ (-((1 - E.φ) / E.φ)) *
      ∫ ν in (0 : ℝ)..n, ν ^ ((1 - E.φ) / E.φ) * deriv (fun m => E.y m z) ν)
    (𝓝[>] 0) (𝓝 0)

/-- Interface for the equilibrium definition and the separately stated boundary assumption. -/
structure SearchEconomySpecification where
  isDynamicEquilibrium : Economy → Paths → Prop
  assumptionOne : Economy → Prop
  equilibrium_iff : ∀ E X, isDynamicEquilibrium E X ↔ EquilibriumConditions E X
  assumption_iff : ∀ E, assumptionOne E ↔ AssumptionOne E

/-- **Search economy with multi-worker firms.** Define dynamic equilibrium by the environment,
value equations, bargaining, optimal vacancy posting, free entry, firm-density transport with
entry at zero employment, and unit-worker accounting above. Record Assumption 1 separately;
it is not a necessary condition in the definition of dynamic equilibrium.

Source: D. Acemoglu and W. B. Hawkins, "Search with multi-worker firms", Theoretical Economics
9(3):583–628 (2014), https://doi.org/10.3982/TE1061, typeset journal article, Section 2
(equations (1)–(3)), Section 3.1 (equations (4)–(8), (10)–(15), and Definition 1), and
Assumption 1 in Section 3.2.

This specifies the classical density case on nonnegative time and employment, with positive
unemployment and aggregate vacancies; no zero-denominator convention is needed on this
domain. Nonnegative entry cost, positive interior matching, and zero meetings on the axes
are explicit economic-domain conditions. Differentiability, integrability, and a right-hand flux
trace are explicit regularity conditions for this case. Entry flux is conditional on each
productivity draw, so integrating it against the probability law gives total entry `e(t)`.
Production is C1 only at positive employment and continuous at zero; productivity monotonicity
is required only at positive employment. Decreasing returns in matching are imposed only when
the other input is positive. The posting maximum is expressed by its attained value, without
an unattained supremum. No equilibrium existence or uniqueness assertion is part of this data. -/
def_wanted searchWithMultiWorkerFirms : SearchEconomySpecification

end

end MathlibExt.Economics.SearchWithMultiWorkerFirmsWanted
