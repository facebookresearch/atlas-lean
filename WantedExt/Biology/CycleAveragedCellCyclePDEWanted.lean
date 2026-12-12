/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace WantedExt.Biology.CycleAveragedCellCyclePDEWanted

open Filter Topology

/-- The piecewise-constant progression speed of Nixson, Byrne, Pitt-Francis and Maini: cells move
through `G₁`, the positions `0 ≤ φ ≤ 1/2`, at speed `v₁ > 0` and through `S/G₂/M`, the positions
`1/2 < φ ≤ 1`, at speed `u > 0`. -/
structure IsTwoPhaseSpeed (v : ℝ → ℝ) (v₁ u : ℝ) : Prop where
  first_pos : 0 < v₁
  second_pos : 0 < u
  on_first : ∀ φ ∈ Set.Icc (0 : ℝ) (1 / 2), v φ = v₁
  on_second : ∀ φ ∈ Set.Ioc (1 / 2 : ℝ) 1, v φ = u

/-- The time a cell takes to traverse the cycle at the two-phase speed, `η₁ = 1/(2v₁) + 1/(2u)`. -/
noncomputable def cycleLength (v₁ u : ℝ) : ℝ := 1 / (2 * v₁) + 1 / (2 * u)

/-- A density `p φ t` of cells at cell-cycle position `φ ∈ [0, 1]` solving the transport model with
no death, `∂_t p + ∂_φ (v p) = 0`, together with the mitosis boundary condition
`v 0 * p 0 t = 2 * (v 1 * p 1 t)` and the initial datum `p₀`. The speed is constant on each phase,
so the conservation law reads `∂_t p = -v φ * ∂_φ p` away from the interface `φ = 1/2`, where the
flux `v p` matches: the limit of `v ψ * p ψ t` as `ψ` decreases to `1/2` equals `v₁ * p (1/2) t`. -/
structure IsCellCycleSolution (p : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (v₁ u : ℝ) (p₀ : ℝ → ℝ) : Prop where
  initial : ∀ φ ∈ Set.Icc (0 : ℝ) 1, p φ 0 = p₀ φ
  time_deriv : ∀ t : ℝ, 0 < t → ∀ φ ∈ Set.Ioo (0 : ℝ) 1, φ ≠ 1 / 2 →
    HasDerivAt (fun s => p φ s) (-(v φ) * deriv (fun ψ => p ψ t) φ) t
  space_deriv : ∀ t : ℝ, 0 < t → ∀ φ ∈ Set.Ioo (0 : ℝ) 1, φ ≠ 1 / 2 →
    DifferentiableAt ℝ (fun ψ => p ψ t) φ
  flux_interface : ∀ t : ℝ, 0 ≤ t →
    Tendsto (fun ψ => u * p ψ t) (𝓝[>] (1 / 2 : ℝ)) (𝓝 (v₁ * p (1 / 2) t))
  mitosis : ∀ t : ℝ, 0 ≤ t → v 0 * p 0 t = 2 * (v 1 * p 1 t)

/-- The total population `N t = ∫₀¹ p φ t dφ`. -/
noncomputable def population (p : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := ∫ φ in (0 : ℝ)..1, p φ t

/-- The proportion of the population in `G₁`, the positions `0 ≤ φ ≤ 1/2`. -/
noncomputable def firstPhaseProportion (p : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ φ in (0 : ℝ)..(1 / 2), p φ t) / population p t

/-- The population doubles over one cycle: `N (t + η₁) = 2 N t`. This is the first half of the
source's Proposition, which obtains it from the explicit form `p φ t = 2 ^ ⌊t / η₁⌋ * p̃ φ τ` given
by the method of characteristics. -/
proof_wanted population_doubling (p : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (v₁ u : ℝ) (p₀ : ℝ → ℝ)
    (hv : IsTwoPhaseSpeed v v₁ u) (hp : IsCellCycleSolution p v v₁ u p₀) (t : ℝ) (ht : 0 ≤ t) :
    population p (t + cycleLength v₁ u) = 2 * population p t

/-- The phase proportions are periodic with the cycle length, for every initial datum: they do not
settle down to a steady state as those of the comparison ODE do. -/
proof_wanted firstPhaseProportion_periodic (p : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (v₁ u : ℝ) (p₀ : ℝ → ℝ)
    (hv : IsTwoPhaseSpeed v v₁ u) (hp : IsCellCycleSolution p v v₁ u p₀) (t : ℝ) (ht : 0 ≤ t) :
    firstPhaseProportion p (t + cycleLength v₁ u) = firstPhaseProportion p t

/-- The cycle-averaged exponential growth rate `β̄ = log 2 / η₁` of the transport model. -/
noncomputable def cycleAveragedRate (v₁ u : ℝ) : ℝ := Real.log 2 / cycleLength v₁ u

/-- In the two-phase speed the cycle-averaged rate is `2 u v₁ log 2 / (u + v₁)`. -/
theorem cycleAveragedRate_eq (v₁ u : ℝ) (hv₁ : 0 < v₁) (hu : 0 < u) :
    cycleAveragedRate v₁ u = 2 * u * v₁ * Real.log 2 / (u + v₁) := by
  have hsum : u + v₁ ≠ 0 := by positivity
  rw [cycleAveragedRate, cycleLength]
  field_simp

/-- The population grows at the cycle-averaged rate: its logarithm, divided by time, tends to
`β̄`. The instantaneous growth rate itself is periodic, not constant. -/
proof_wanted tendsto_log_population (p : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (v₁ u : ℝ) (p₀ : ℝ → ℝ)
    (hv : IsTwoPhaseSpeed v v₁ u) (hp : IsCellCycleSolution p v v₁ u p₀)
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 < population p t) :
    Tendsto (fun t => Real.log (population p t) / t) atTop (𝓝 (cycleAveragedRate v₁ u))

/-- The comparison two-compartment ODE model `G₁' = -k₁ G₁ + 2 k₂ G₂`, `G₂' = k₁ G₁ - k₂ G₂`, with
transition rates `k₁, k₂ > 0`. -/
structure IsTwoCompartmentSolution (G₁ G₂ : ℝ → ℝ) (k₁ k₂ : ℝ) : Prop where
  first_pos : 0 < k₁
  second_pos : 0 < k₂
  first_deriv : ∀ t : ℝ, HasDerivAt G₁ (-k₁ * G₁ t + 2 * k₂ * G₂ t) t
  second_deriv : ∀ t : ℝ, HasDerivAt G₂ (k₁ * G₁ t - k₂ * G₂ t) t

/-- The dominant eigenvalue of the two-compartment rate matrix,
`λ₊ = (-(k₁ + k₂) + √(k₁² + 6 k₁ k₂ + k₂²)) / 2`. -/
noncomputable def dominantEigenvalue (k₁ k₂ : ℝ) : ℝ :=
  (-(k₁ + k₂) + Real.sqrt (k₁ ^ 2 + 6 * k₁ * k₂ + k₂ ^ 2)) / 2

/-- The ODE population grows at the dominant eigenvalue, unlike the transport model, whose growth
rate oscillates about its average. -/
proof_wanted tendsto_log_twoCompartment (G₁ G₂ : ℝ → ℝ) (k₁ k₂ : ℝ)
    (h : IsTwoCompartmentSolution G₁ G₂ k₁ k₂) (hpos : ∀ t : ℝ, 0 ≤ t → 0 < G₁ t + G₂ t) :
    Tendsto (fun t => Real.log (G₁ t + G₂ t) / t) atTop (𝓝 (dominantEigenvalue k₁ k₂))

/-- The second-compartment proportion of the ODE converges to `λ₊ / k₂`, whatever the initial
condition, which is the behaviour the transport model does not have. -/
proof_wanted tendsto_twoCompartment_proportion (G₁ G₂ : ℝ → ℝ) (k₁ k₂ : ℝ)
    (h : IsTwoCompartmentSolution G₁ G₂ k₁ k₂) (hpos : ∀ t : ℝ, 0 ≤ t → 0 < G₁ t + G₂ t) :
    Tendsto (fun t => G₂ t / (G₁ t + G₂ t)) atTop (𝓝 (dominantEigenvalue k₁ k₂ / k₂))

/-- The source's Theorem 1, on matching the ODE to the transport model at fixed speeds. The
matched rates depend on the initial phase ratio `s` through `k₁`, while the growth rate `λ₊` does
not, so the two are tied by `k₂ = λ₊ (1 + 2 k₁) / (2 (k₁ - λ₊))`; hence two initial ratios that
give the same `k₁` give the same `k₂`. -/
theorem secondRate_eq_of_firstRate_eq (k₁ k₂ : ℝ → ℝ) (lam : ℝ)
    (hmatch : ∀ s : ℝ, k₂ s = lam * (1 + 2 * k₁ s) / (2 * (k₁ s - lam)))
    (s₁ s₂ : ℝ) (hs : k₁ s₁ = k₁ s₂) :
    k₂ s₁ = k₂ s₂ := by
  rw [hmatch s₁, hmatch s₂, hs]

/-- The dominant eigenvalue is a root of the characteristic polynomial of the two-compartment rate
matrix, `λ² + (k₁ + k₂) λ - k₁ k₂ = 0`. -/
theorem dominantEigenvalue_isRoot (k₁ k₂ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    dominantEigenvalue k₁ k₂ ^ 2 + (k₁ + k₂) * dominantEigenvalue k₁ k₂ - k₁ * k₂ = 0 := by
  have hdisc : (0 : ℝ) ≤ k₁ ^ 2 + 6 * k₁ * k₂ + k₂ ^ 2 := by positivity
  have hsq : Real.sqrt (k₁ ^ 2 + 6 * k₁ * k₂ + k₂ ^ 2) ^ 2 = k₁ ^ 2 + 6 * k₁ * k₂ + k₂ ^ 2 :=
    Real.sq_sqrt hdisc
  rw [dominantEigenvalue]
  nlinarith [hsq]

end WantedExt.Biology.CycleAveragedCellCyclePDEWanted
