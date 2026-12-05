/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Periodic orbit of a periodically forced linear difference equation

For `p`-periodic matrix and forcing sequences `Υ` and `Λ`, the linear recurrence
`x (t + 1) = Υ t *ᵥ x t + Λ t` has a unique `p`-periodic solution when the
monodromy matrix `Φ = Φ (p, 0)` has spectral radius below one, every solution
converges to it geometrically, and the periodic orbit is nonnegative for
nonnegative data.
-/

@[expose] public section

namespace WantedExt.Biology.ForcedLinearRecurrencePeriodicOrbitWanted

open scoped Matrix BigOperators ENNReal

/-- Transition matrix `Φ (t, s) = Υ (t - 1) ⋯ Υ (s)` of the recurrence
`x (t + 1) = Υ t *ᵥ x t + Λ t`, with `Φ (s, s) = 1`. For `t < s` the product is
empty and the value is totalized to `1`. -/
def transMat (η : ℕ) (Υ : ℕ → Matrix (Fin η) (Fin η) ℝ) (t s : ℕ) :
    Matrix (Fin η) (Fin η) ℝ :=
  Nat.rec (motive := fun _ => Matrix (Fin η) (Fin η) ℝ) 1
    (fun k acc => Υ (s + k) * acc) (t - s)

/-- Monodromy matrix `Φ = Φ (p, 0)` over one period. -/
def monodromy (η : ℕ) (Υ : ℕ → Matrix (Fin η) (Fin η) ℝ) (p : ℕ) :
    Matrix (Fin η) (Fin η) ℝ :=
  transMat η Υ p 0

/-- Solutions of the forced linear recurrence `x (t + 1) = Υ t *ᵥ x t + Λ t`. -/
def IsSolution (η : ℕ) (Υ : ℕ → Matrix (Fin η) (Fin η) ℝ) (Λ : ℕ → (Fin η → ℝ))
    (x : ℕ → (Fin η → ℝ)) : Prop :=
  ∀ (t : ℕ), x (t + 1) = Υ t *ᵥ x t + Λ t

/-- **Periodic orbit of a periodically forced linear difference equation.**
Let `p ≥ 1` and let `Υ (t)` be an `η × η` real matrix and `Λ (t)` a real `η`-vector,
both `p`-periodic. If every eigenvalue of the monodromy matrix `Φ = Φ (p, 0)` lies
strictly inside the unit circle, i.e. `ρ (Φ) < 1`, then the system
`x (t + 1) = Υ t *ᵥ x t + Λ t` has a unique `p`-periodic solution `x⋆` with initial
value `x⋆ 0 = (1 - Φ)⁻¹ *ᵥ ∑ s ∈ Finset.range p, Φ (p, s + 1) *ᵥ Λ s`, every solution
satisfies `x t - x⋆ t → 0` geometrically as `t → ∞`, and `x⋆ ≥ 0` whenever
`Υ ≥ 0` and `Λ ≥ 0`.

The spectral radius is that of the complexification,
`spectralRadius ℂ (Φ.map (algebraMap ℝ ℂ))`, and `(1 - Φ)⁻¹` is `Matrix.inv`,
which is totalized at singular matrices.

Source: N. Chitnis, D. Hardy and T. Smith, "A periodically-forced mathematical model
for the seasonal dynamics of malaria in mosquitoes", Bulletin of Mathematical Biology
(2012), Section 2, Theorem 2.1 (proved via Cushing's theorem on periodic difference
equations), https://doi.org/10.1007/s11538-011-9710-0. -/
theorem_wanted forced_linear_recurrence_periodic_orbit
    (η p : ℕ) (hp : 1 ≤ p)
    (Υ : ℕ → Matrix (Fin η) (Fin η) ℝ) (Λ : ℕ → (Fin η → ℝ))
    (hΥ : ∀ (t : ℕ), Υ (t + p) = Υ t) (hΛ : ∀ (t : ℕ), Λ (t + p) = Λ t)
    (hρ : spectralRadius ℂ ((monodromy η Υ p).map (algebraMap ℝ ℂ)) < 1) :
    ∃ xstar : ℕ → (Fin η → ℝ),
      IsSolution η Υ Λ xstar ∧ Function.Periodic xstar p ∧
      xstar 0 = (1 - monodromy η Υ p)⁻¹ *ᵥ
        (∑ s ∈ Finset.range p, transMat η Υ p (s + 1) *ᵥ Λ s) ∧
      (∀ x : ℕ → (Fin η → ℝ), IsSolution η Υ Λ x →
        ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧
          ∀ (t : ℕ) (i : Fin η), |x t i - xstar t i| ≤ C * r ^ t) ∧
      ((∀ (t : ℕ) (i j : Fin η), 0 ≤ Υ t i j) →
        (∀ (t : ℕ) (i : Fin η), 0 ≤ Λ t i) →
          ∀ (t : ℕ) (i : Fin η), 0 ≤ xstar t i) ∧
      ∀ y : ℕ → (Fin η → ℝ), IsSolution η Υ Λ y → Function.Periodic y p → y = xstar

end WantedExt.Biology.ForcedLinearRecurrencePeriodicOrbitWanted
