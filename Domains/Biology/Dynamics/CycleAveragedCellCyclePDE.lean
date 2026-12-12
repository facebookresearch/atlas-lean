/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-!
# Cycle-averaged growth of a phase-structured cell-cycle PDE

R. E. Nixson, H. M. Byrne, J. M. Pitt-Francis and P. K. Maini, "Characterising the behaviour of a
structured PDE model of the cell cycle in contrast to a corresponding ODE system", *Bulletin of
Mathematical Biology* 87 (2025), no. 7, article 93, doi:10.1007/s11538-025-01472-8, compare a
transport model of the cell cycle with a two-compartment ODE. This module carries the two models
and the elementary results about them.

Locators, read in the open-access full text: the transport model and its mitosis boundary
condition in §2 with the piecewise-constant speed (5) and the initial data (6); the phase
proportions (15) and (16); the cycle length `η₁` and the growth rate (31) with its average (34);
the ODE (37) with its steady proportion (39) and growth rate (40); and the matching relations
(41), (42) and (49) with Theorem 1.

The source's own solutions (11) to (14) are piecewise constant and jump along characteristics;
`IsCellCycleSolution` below is the classical formulation, which asks for a continuously
differentiable density on each open phase strip, so those solutions are not covered by it. The
results this graph does not prove are stated in
`WantedExt.Biology.CycleAveragedCellCyclePDEWanted`.
-/

namespace Domains.Biology.Dynamics.CycleAveragedCellCyclePDE

open Filter Topology

/-- The piecewise-constant progression speed of the source, its (5): cells move through `G₁`, the
positions `0 ≤ φ ≤ 1/2`, at speed `v₁ > 0` and through `S/G₂/M`, the positions `1/2 < φ ≤ 1`, at
speed `u > 0`. -/
structure IsTwoPhaseSpeed (v : ℝ → ℝ) (v₁ u : ℝ) : Prop where
  first_pos : 0 < v₁
  second_pos : 0 < u
  on_first : ∀ φ ∈ Set.Icc (0 : ℝ) (1 / 2), v φ = v₁
  on_second : ∀ φ ∈ Set.Ioc (1 / 2 : ℝ) 1, v φ = u

/-- The time a cell takes to traverse the cycle at the two-phase speed, `η₁ = 1/(2v₁) + 1/(2u)`. -/
noncomputable def cycleLength (v₁ u : ℝ) : ℝ := 1 / (2 * v₁) + 1 / (2 * u)

/-- A density `p φ t` of cells at cell-cycle position `φ ∈ [0, 1]` solving the transport model with
no death, `∂_t p + ∂_φ (v p) = 0`, with the mitosis boundary condition `v₁ p(0, t) = 2 u p(1, t)`
and the initial datum `p₀`.

The density is asked to be continuously differentiable on each open phase strip and continuous in
time up to `t = 0`, and continuous in position on `[0, 1/2]` and on `(1/2, 1]`, which ties the
values at `0`, at `1/2` and at `1` to the interior. Across the interface the flux matches: the
limit of `u p(ψ, t)` as `ψ` decreases to `1/2` equals `v₁ p(1/2, t)`, so the density itself jumps
by `v₁/u` there. Since the speed is constant on each phase, the conservation law reads
`∂_t p = -v φ ∂_φ p` away from the interface. -/
structure IsCellCycleSolution (p : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (v₁ u : ℝ) (p₀ : ℝ → ℝ) : Prop where
  initial : ∀ φ ∈ Set.Icc (0 : ℝ) 1, p φ 0 = p₀ φ
  continuous_time : ∀ φ ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (fun t => p φ t) (Set.Ici 0)
  continuous_first : ∀ t : ℝ, 0 ≤ t → ContinuousOn (fun ψ => p ψ t) (Set.Icc 0 (1 / 2))
  continuous_second : ∀ t : ℝ, 0 ≤ t → ContinuousOn (fun ψ => p ψ t) (Set.Ioc (1 / 2) 1)
  smooth_first : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => p q.1 q.2)
    (Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioi (0 : ℝ))
  smooth_second : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => p q.1 q.2)
    (Set.Ioo (1 / 2 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ))
  transport : ∀ t : ℝ, 0 < t → ∀ φ ∈ Set.Ioo (0 : ℝ) 1, φ ≠ 1 / 2 →
    HasDerivAt (fun s => p φ s) (-(v φ) * deriv (fun ψ => p ψ t) φ) t
  flux_interface : ∀ t : ℝ, 0 ≤ t →
    Tendsto (fun ψ => u * p ψ t) (𝓝[>] (1 / 2 : ℝ)) (𝓝 (v₁ * p (1 / 2) t))
  mitosis : ∀ t : ℝ, 0 ≤ t → v₁ * p 0 t = 2 * (u * p 1 t)

/-- The total population `N t = ∫₀¹ p φ t dφ`. -/
noncomputable def population (p : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := ∫ φ in (0 : ℝ)..1, p φ t

/-- The proportion of the population in `G₁`, the positions `0 ≤ φ ≤ 1/2`, the source's (15). -/
noncomputable def firstPhaseProportion (p : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ φ in (0 : ℝ)..(1 / 2), p φ t) / population p t

/-- The cycle-averaged exponential growth rate `β̄ = log 2 / η₁` of the transport model, the
source's (34). -/
noncomputable def cycleAveragedRate (v₁ u : ℝ) : ℝ := Real.log 2 / cycleLength v₁ u

/-- In the two-phase speed the cycle-averaged rate is `2 u v₁ log 2 / (u + v₁)`. -/
theorem cycleAveragedRate_eq (v₁ u : ℝ) (hv₁ : 0 < v₁) (hu : 0 < u) :
    cycleAveragedRate v₁ u = 2 * u * v₁ * Real.log 2 / (u + v₁) := by
  have hsum : u + v₁ ≠ 0 := by positivity
  rw [cycleAveragedRate, cycleLength]
  field_simp

/-- The comparison two-compartment ODE model of the source's (37), `G₁' = -k₁ G₁ + 2 k₂ G₂` and
`G₂' = k₁ G₁ - k₂ G₂`, with transition rates `k₁, k₂ > 0` and nonnegative initial compartments,
not both zero, as the source assumes. -/
structure IsTwoCompartmentSolution (G₁ G₂ : ℝ → ℝ) (k₁ k₂ : ℝ) : Prop where
  first_pos : 0 < k₁
  second_pos : 0 < k₂
  first_initial : 0 ≤ G₁ 0
  second_initial : 0 ≤ G₂ 0
  initial_pos : 0 < G₁ 0 + G₂ 0
  first_deriv : ∀ t : ℝ, HasDerivAt G₁ (-k₁ * G₁ t + 2 * k₂ * G₂ t) t
  second_deriv : ∀ t : ℝ, HasDerivAt G₂ (k₁ * G₁ t - k₂ * G₂ t) t

/-- The dominant eigenvalue of the two-compartment rate matrix, the source's (40),
`λ₊ = (-(k₁ + k₂) + √(k₁² + 6 k₁ k₂ + k₂²)) / 2`. -/
noncomputable def dominantEigenvalue (k₁ k₂ : ℝ) : ℝ :=
  (-(k₁ + k₂) + Real.sqrt (k₁ ^ 2 + 6 * k₁ * k₂ + k₂ ^ 2)) / 2

/-- The dominant eigenvalue is a root of the characteristic polynomial of the two-compartment rate
matrix, `λ² + (k₁ + k₂) λ - k₁ k₂ = 0`. -/
theorem dominantEigenvalue_isRoot (k₁ k₂ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    dominantEigenvalue k₁ k₂ ^ 2 + (k₁ + k₂) * dominantEigenvalue k₁ k₂ - k₁ * k₂ = 0 := by
  have hdisc : (0 : ℝ) ≤ k₁ ^ 2 + 6 * k₁ * k₂ + k₂ ^ 2 := by positivity
  have hsq : Real.sqrt (k₁ ^ 2 + 6 * k₁ * k₂ + k₂ ^ 2) ^ 2 = k₁ ^ 2 + 6 * k₁ * k₂ + k₂ ^ 2 :=
    Real.sq_sqrt hdisc
  rw [dominantEigenvalue]
  nlinarith [hsq]

/-- The dominant eigenvalue is smaller than the first rate. -/
theorem dominantEigenvalue_lt_first (k₁ k₂ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    dominantEigenvalue k₁ k₂ < k₁ := by
  have hroot := dominantEigenvalue_isRoot k₁ k₂ hk₁ hk₂
  nlinarith [hroot, sq_nonneg (dominantEigenvalue k₁ k₂ - k₁),
    sq_nonneg (dominantEigenvalue k₁ k₂ + k₁)]

/-- The second rate is determined by the first and the growth rate: `k₂ = λ₊ (λ₊ + k₁)/(k₁ - λ₊)`.
This is the source's matching relation; its printed (42) and (49), which give
`k₂ = λ₊ (1 + 2 k₁)/(2 (k₁ - λ₊))`, disagree with its own steady state and with its numbers, where
`k₁ = 0.11455` goes with `k₂ = 0.05541`, and the relation derived here is the one that reproduces
them. -/
theorem secondRate_eq (k₁ k₂ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    k₂ = dominantEigenvalue k₁ k₂ * (dominantEigenvalue k₁ k₂ + k₁) /
      (k₁ - dominantEigenvalue k₁ k₂) := by
  have hroot := dominantEigenvalue_isRoot k₁ k₂ hk₁ hk₂
  have hlt := dominantEigenvalue_lt_first k₁ k₂ hk₁ hk₂
  have hne : k₁ - dominantEigenvalue k₁ k₂ ≠ 0 := by linarith
  field_simp
  nlinarith [hroot]

/-- The source's Theorem 1, with the matching relation corrected: at fixed speeds the growth rate
`λ₊` does not depend on the initial phase ratio, so two ratios giving the same first rate give the
same second rate. -/
theorem secondRate_eq_of_firstRate_eq (k₁ k₂ : ℝ → ℝ) (lam : ℝ)
    (hfirst : ∀ s : ℝ, 0 < k₁ s) (hsecond : ∀ s : ℝ, 0 < k₂ s)
    (hlam : ∀ s : ℝ, dominantEigenvalue (k₁ s) (k₂ s) = lam)
    (s₁ s₂ : ℝ) (hs : k₁ s₁ = k₁ s₂) :
    k₂ s₁ = k₂ s₂ := by
  rw [secondRate_eq (k₁ s₁) (k₂ s₁) (hfirst s₁) (hsecond s₁),
    secondRate_eq (k₁ s₂) (k₂ s₂) (hfirst s₂) (hsecond s₂), hlam s₁, hlam s₂, hs]

end Domains.Biology.Dynamics.CycleAveragedCellCyclePDE
