/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Bounds.Defs

/-! # Best-effort testing for the SIDUR epidemic model -/

@[expose] public section

namespace WantedExt.Biology.BestEffortTestingWanted

open MeasureTheory Set

/-- The susceptible, undetected infected, isolated infected, unidentified recovered,
and identified removed populations of the SIDUR model. -/
structure SIDURState where
  susceptible : ℝ
  undetected : ℝ
  detected : ℝ
  recovered : ℝ
  removed : ℝ

/-- Population eligible for testing at specificity `θ`. -/
noncomputable def testablePopulation (θ : ℝ) (x : SIDURState) : ℝ :=
  x.undetected + (1 - θ) * (x.susceptible + x.recovered)

/-- The undetected-infection component of the SIDUR vector field at testing rate `v`.
At a coefficient switch this specifies instantaneous growth, without asserting that
the trajectory has a classical derivative there. -/
noncomputable def infectionGrowth (N γ β θ v : ℝ) (x : SIDURState) : ℝ :=
  (β * x.susceptible / N - v / testablePopulation θ x - γ) * x.undetected

/-- Effective reproduction number for a positive population and testable population,
positive recovery rate, and nonnegative testing rate. -/
noncomputable def effectiveReproduction (N γ β θ v : ℝ) (x : SIDURState) : ℝ :=
  β / (v / testablePopulation θ x + γ) * (x.susceptible / N)

/-- The BEST threshold, including zero when infection pressure does not exceed recovery. -/
noncomputable def bestEffortRate (N γ β θ : ℝ) (x : SIDURState) : ℝ :=
  testablePopulation θ x * max (β * x.susceptible / N - γ) 0

/-- A closed, nonnegative SIDUR trajectory on `J`, with positive testable population.
The four transfer flows are integrable on every closed subinterval, and all five
balance equations hold in integral form. Thus trajectories are locally absolutely
continuous and obey the ODE almost everywhere; piecewise-constant coefficients and
switches are permitted. -/
def IsSIDUR (N γ ρ : ℝ) (β θ u : ℝ → ℝ) (x : ℝ → SIDURState) (J : Set ℝ) : Prop :=
  let infection := fun t => β t * (x t).susceptible * (x t).undetected / N
  let detection := fun t => u t * (x t).undetected / testablePopulation (θ t) (x t)
  let recovery := fun t => γ * (x t).undetected
  let removal := fun t => ρ * (x t).detected
  (∀ t ∈ J,
    0 ≤ (x t).susceptible ∧ 0 ≤ (x t).undetected ∧ 0 ≤ (x t).detected ∧
    0 ≤ (x t).recovered ∧ 0 ≤ (x t).removed ∧
    (x t).susceptible + (x t).undetected + (x t).detected +
      (x t).recovered + (x t).removed = N ∧
    0 ≤ β t ∧ θ t ∈ Icc 0 1 ∧ 0 ≤ u t ∧ 0 < testablePopulation (θ t) (x t)) ∧
  (∀ s ∈ J, ∀ t ∈ J, s ≤ t →
    IntervalIntegrable infection volume s t ∧ IntervalIntegrable detection volume s t ∧
    IntervalIntegrable recovery volume s t ∧ IntervalIntegrable removal volume s t ∧
    (x t).susceptible - (x s).susceptible = ∫ r in s..t, -infection r ∧
    (x t).undetected - (x s).undetected =
      ∫ r in s..t, infection r - detection r - recovery r ∧
    (x t).detected - (x s).detected = ∫ r in s..t, detection r - removal r ∧
    (x t).recovered - (x s).recovered = ∫ r in s..t, recovery r ∧
    (x t).removed - (x s).removed = ∫ r in s..t, removal r)

/-- **BEST policy.** On a nonempty interval `[a, b)`, with non-increasing infection
rate and non-decreasing specificity, the initial BEST threshold is nonnegative and
stops instantaneous undetected-infection growth. When infection is present at `a`,
it is the least nonnegative rate with this property. The frozen threshold policy,
and every testing schedule above it, make undetected infection non-increasing.
Strictly greater testing makes it strictly decreasing while infection stays positive.
Every nonnegative rate below the threshold gives positive initial growth when
infection is present. If infection pressure is at most recovery, the threshold is zero.

The integral solution convention accommodates the sources' piecewise-constant
coefficients and almost-everywhere dynamics. Positivity of the testable population
makes the divisions meaningful. Infection positivity is necessary for strict decline
and initial minimality: an empty infected compartment has zero instantaneous growth.
Initial growth is evaluated using the vector field, including at the intervention
endpoint; it agrees with the right derivative when all coefficients are
right-continuous there. The sources' wording about continued spreading below
the initial threshold is interpreted locally at `a`: a subsequent permitted fall
in infection rate can stop growth, so growth throughout `[a, b)` is not asserted.

Sources: M. U. B. Niazi et al., "Effective Testing Policies for Controlling an
Epidemic Outbreak", arXiv:2109.12553, Section 2, Assumption 1, and Section 3,
Proposition 3, https://doi.org/10.48550/arXiv.2109.12553; published in CDC (2021),
2806–2811, https://doi.org/10.1109/cdc45484.2021.9683300.
M. U. B. Niazi et al., "Modeling and Control of Epidemics through Testing Policies",
arXiv:2010.15438, Section 2, Proposition 1 and Lemma 6,
https://doi.org/10.48550/arXiv.2010.15438; published in Annual Reviews in Control
52 (2021), 554–572, https://doi.org/10.1016/j.arcontrol.2021.09.004. -/
public theorem_wanted bestEffort_testing_policy
    (N γ ρ a b : ℝ) (β θ u : ℝ → ℝ) (x : ℝ → SIDURState)
    (hN : 0 < N) (hγ : 0 < γ) (hρ : 0 < ρ) (ha : 0 ≤ a) (hab : a < b)
    (hmodel : IsSIDUR N γ ρ β θ u x (Ico a b))
    (hβ : AntitoneOn β (Ico a b)) (hθ : MonotoneOn θ (Ico a b)) :
    let c := bestEffortRate N γ (β a) (θ a) (x a)
    (0 ≤ c ∧ infectionGrowth N γ (β a) (θ a) c (x a) ≤ 0) ∧
    (0 < (x a).undetected →
      IsLeast {v : ℝ | 0 ≤ v ∧ infectionGrowth N γ (β a) (θ a) v (x a) ≤ 0} c) ∧
    ((∀ t ∈ Ico a b, u t = c) → AntitoneOn (fun t => (x t).undetected) (Ico a b)) ∧
    ((∀ t ∈ Ico a b, c ≤ u t) → AntitoneOn (fun t => (x t).undetected) (Ico a b)) ∧
    ((∀ t ∈ Ico a b, 0 < (x t).undetected) → (∀ t ∈ Ico a b, c < u t) →
      StrictAntiOn (fun t => (x t).undetected) (Ico a b)) ∧
    (∀ v : ℝ, 0 ≤ v → v < c → 0 < (x a).undetected →
      0 < infectionGrowth N γ (β a) (θ a) v (x a)) ∧
    (β a * (x a).susceptible / N ≤ γ → c = 0)

end WantedExt.Biology.BestEffortTestingWanted
