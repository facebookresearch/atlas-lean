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
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.Defs

@[expose] public section

namespace WantedExt.Biology.McKendrickMaturationWanted

open MeasureTheory

/-- Coefficients and initial data for the maturation models. All scalar bounds are real,
hence finite. The values of the age density at negative ages are unused. -/
structure Parameters where
  V : ℝ → ℝ
  μ : ℝ → ℝ
  K : ℝ → ℝ
  F : ℝ × ℝ → ℝ
  γ : ℝ → ℝ
  β : ℝ
  t₀ : ℝ
  Vmin : ℝ
  Vmax : ℝ
  Vstar : ℝ
  γmax : ℝ
  f : ℝ → ℝ
  x₀ : ℝ
  ρ : ℝ → ℝ

/-- Shared restrictions, including a Lebesgue probability density on nonnegative ages.
`IntegrableOn` includes almost-everywhere strong measurability and absolute integrability. -/
structure AdmissibleParameters (p : Parameters) : Prop where
  birth_positive : 0 < p.β
  ageing_continuous : Continuous p.V
  ageing_min_positive : 0 < p.Vmin
  ageing_bounds : ∀ t, p.Vmin ≤ p.V t ∧ p.V t ≤ p.Vmax
  ageing_history : ∀ t, t ≤ p.t₀ → p.V t = p.Vstar
  mortality_continuous : Continuous p.μ
  mortality_nonnegative : ∀ z, 0 ≤ p.μ z
  density_nonnegative : ∀ a, 0 ≤ a → 0 ≤ p.K a
  density_integrable : IntegrableOn p.K (Set.Ici 0) volume
  density_normalized : (∫ a in Set.Ici (0 : ℝ), p.K a) = 1

/-- The maturation-age survival function. -/
noncomputable def survival (p : Parameters) (a : ℝ) : ℝ :=
  1 - ∫ σ in (0 : ℝ)..a, p.K σ

/-- The maturation hazard along an ageing path at time `t`. -/
noncomputable def hazard (p : Parameters) (t a : ℝ) : ℝ :=
  p.V t * p.K a / survival p a

/-- The number of immature individuals maturing per unit time. -/
noncomputable def maturationInflux (p : Parameters) (n : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ a in Set.Ici (0 : ℝ), hazard p t a * n t a

/-- Age accumulated over the preceding `φ` units of time. -/
noncomputable def accumulatedAge (p : Parameters) (t φ : ℝ) : ℝ :=
  ∫ s in (t - φ)..t, p.V s

/-- The integrand in the distributed-delay influx, before multiplication by `V(t)`. -/
noncomputable def delayKernel (p : Parameters) (x : ℝ → ℝ) (t φ : ℝ) : ℝ :=
  p.K (accumulatedAge p t φ) * (p.β * x (t - φ) / p.V (t - φ)) *
    Real.exp (-(∫ s in (t - φ)..t, p.μ (x s)))

/-- The distributed-delay maturation influx. -/
noncomputable def delayInflux (p : Parameters) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  p.V t * ∫ φ in Set.Ici (0 : ℝ), delayKernel p x t φ

/-- A classical solution of the age-structured equations on the interior
`t > t₀`, `a > 0`, with birth boundary and initial data on their closed domains.
Joint continuity of `n` on the closed time–age domain links the interior to these
data; right continuity of `x` at `t₀` links its future values to its value there.
The coupling integral is required to be finite at every real time. -/
structure IsAgeStructuredSolution (p : Parameters) (n : ℝ → ℝ → ℝ)
    (x : ℝ → ℝ) : Prop where
  density_continuous : ContinuousOn (Function.uncurry n) (Set.Ici p.t₀ ×ˢ Set.Ici 0)
  mature_initial_continuous : ContinuousWithinAt x (Set.Ici p.t₀) p.t₀
  survival_positive : ∀ a, 0 ≤ a → 0 < survival p a
  coupling_integrable : ∀ t,
    IntegrableOn (fun a => hazard p t a * n t a) (Set.Ici 0) volume
  transport : ∀ t, p.t₀ < t → ∀ a, 0 < a → ∃ nt na : ℝ,
    HasDerivAt (fun s => n s a) nt t ∧
    HasDerivAt (n t) na a ∧
    nt + p.V t * na = -(p.μ (x t) + hazard p t a) * n t a
  birth_boundary : ∀ t, p.t₀ ≤ t → p.V t * n t 0 = p.β * x t
  initial_density : ∀ a, 0 ≤ a → n p.t₀ a = p.f a ∧ 0 ≤ p.f a
  mature_equation : ∀ t, p.t₀ < t →
    HasDerivAt x (p.F (x t, maturationInflux p n t) - p.γ (x t) * x t) t
  mature_initial : x 0 = p.x₀

/-- A solution of the separately specified delay initial-value problem.
The history conditions concern only `(-∞, t₀]`; right continuity of `x` at `t₀`
links the future solution to `ρ(t₀)`. Integrability of both the inner
mortality integral and the outer kernel excludes totalized divergent integrals. -/
structure IsDelaySolution (p : Parameters) (x : ℝ → ℝ) : Prop where
  mature_initial_continuous : ContinuousWithinAt x (Set.Ici p.t₀) p.t₀
  influx_C1 : ContDiff ℝ 1 p.F
  clearance_C1 : ContDiff ℝ 1 p.γ
  influx_positive : ∀ u v, 0 < u ∨ 0 < v → 0 < p.F (u, v)
  influx_zero : p.F (0, 0) = 0
  clearance_bound : ∀ u, p.γ u < p.γmax
  history_bounded : ∃ B : ℝ, ∀ s, s ≤ p.t₀ → |p.ρ s| ≤ B
  history_uniformContinuous : UniformContinuousOn p.ρ (Set.Iic p.t₀)
  mortality_interval_integrable : ∀ t, p.t₀ < t → ∀ φ, 0 ≤ φ →
    IntervalIntegrable (fun s => p.μ (x s)) volume (t - φ) t
  delay_absolute_integrable : ∀ t, p.t₀ < t →
    IntegrableOn (delayKernel p x t) (Set.Ici 0) volume
  mature_equation : ∀ t, p.t₀ < t →
    HasDerivAt x (p.F (x t, delayInflux p x t) - p.γ (x t) * x t) t
  history : ∀ s, s ≤ p.t₀ → x s = p.ρ s

/-- The McKendrick maturation model with variable ageing rate and its separately
specified state-dependent distributed-delay initial-value problem, represented by
exact solution predicates. Immature density `n(t,a)` uses nonnegative ages; only
mature individuals `x(t)` reproduce, at rate `β x(t)`. The age-structured predicate
includes positive finite-age survival, transport, birth boundary, nonnegative initial
density, finite coupling integrals, and the mature equation with `x(0) = x₀`.
Joint continuity of `n` on `[t₀, ∞) × [0, ∞)` ties the interior to the initial
density and birth boundary. Both predicates require right continuity of `x` at `t₀`;
in the delay problem this ties the future solution to the prescribed history value.
The delay predicate uses the displayed accumulated age and influx, joint `C¹`
regularity of `F`, the stated disjunctive positivity condition, a strict finite
clearance bound, and bounded uniformly continuous history on `(-∞, t₀]`.
No equivalence, existence, uniqueness, or stability assertion is included.

Lebesgue integrability supplies the density's analytical conditions and absolute
convergence of the delay kernel; the inner mortality integral is also required to
be integrable. The PDE and mature ODE hold after the initial time, with transport
on positive ages; the boundary holds for `t ≥ t₀` and the initial density for `a ≥ 0`.

Source: T. Cassidy, M. Craig and A. R. Humphries, "Equivalences between age
structured models and state dependent distributed delay differential equations",
Mathematical Biosciences and Engineering 16(5) (2019), 5419–5450,
https://doi.org/10.3934/mbe.2019270, Section 2, Eqs. (2.1), (2.2), (2.4), (2.6),
Theorem 2.1 and its proof (pp. 5421–5424), and Section 3, Eqs. (3.1)–(3.3)
and the bounded uniformly continuous history class (pp. 5425–5426). -/
def_wanted mckendrick_maturation_model (p : Parameters) (hp : AdmissibleParameters p) :
    {models : ((ℝ → ℝ → ℝ) → (ℝ → ℝ) → Prop) × ((ℝ → ℝ) → Prop) //
      (∀ n x, models.1 n x ↔ IsAgeStructuredSolution p n x) ∧
      (∀ x, models.2 x ↔ IsDelaySolution p x)}

end WantedExt.Biology.McKendrickMaturationWanted
