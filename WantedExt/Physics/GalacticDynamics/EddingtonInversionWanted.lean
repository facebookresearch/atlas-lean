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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Eddington's Abel inversion for isotropic spherical systems -/

open MeasureTheory Set

namespace WantedExt.Physics.GalacticDynamics

@[expose] public section

/-- `f` is an integrable ergodic distribution function on `(0, Ψ₀]` generating the density
`ν(Ψ) = 4π ∫₀^Ψ f(ℰ) √(2(Ψ - ℰ)) dℰ` for every `Ψ ∈ [0, Ψ₀]`. -/
def galEddingtonSolves (Ψ₀ : ℝ) (ν f : ℝ → ℝ) : Prop :=
  IntegrableOn f (Ioc 0 Ψ₀) ∧
  ∀ Ψ ∈ Icc 0 Ψ₀, ν Ψ = 4 * Real.pi * ∫ E in (0 : ℝ)..Ψ, f E * Real.sqrt (2 * (Ψ - E))

/-- Abel transform `G(ℰ) = ∫₀^ℰ ν'(Ψ) / √(ℰ - Ψ) dΨ` of `dν/dΨ`. -/
noncomputable def galEddingtonAbel (ν : ℝ → ℝ) (E : ℝ) : ℝ :=
  ∫ Ψ in (0 : ℝ)..E, deriv ν Ψ / Real.sqrt (E - Ψ)

end

/-- **Eddington's formula.** For an ergodic distribution function `f(ℰ)`, vanishing for
`ℰ ≤ 0`, the velocity integral `∫ f(Ψ - ½|v|²) d³v` equals `4π ∫₀^Ψ f(ℰ)√(2(Ψ - ℰ)) dℰ`. Let
`ν ∈ C¹([0, Ψ₀]) ∩ C²((0, Ψ₀])` with `ν'' ∈ L¹(0, Ψ₀)` and `ν(0) = 0` (forced by the integral
equation at `Ψ = 0`). Then the integral equation has a solution, any two integrable solutions
agree a.e., every solution equals a.e.
`f(ℰ) = (1/(√8 π²)) d/dℰ ∫₀^ℰ ν'(Ψ) dΨ / √(ℰ - Ψ)
      = (1/(√8 π²)) [∫₀^ℰ ν''(Ψ) dΨ / √(ℰ - Ψ) + ν'(0)/√ℰ]`,
and a nonnegative solution exists iff `ℰ ↦ ∫₀^ℰ ν'(Ψ) dΨ / √(ℰ - Ψ)` is non-decreasing on
`[0, Ψ₀]`.

Sources: A. S. Eddington, "The distribution of stars in globular clusters", Mon. Not. R. Astron.
Soc. 76 (1916), 572–585, <https://doi.org/10.1093/mnras/76.7.572>; J. Binney and S. Tremaine,
*Galactic Dynamics*, 2nd ed. (Princeton University Press, 2008), Section 4.3 and Appendix B. -/
public theorem_wanted eddington_abel_inversion (Ψ₀ : ℝ) (hΨ₀ : 0 < Ψ₀) (ν : ℝ → ℝ)
    (hν₁ : ContDiffOn ℝ 1 ν (Icc 0 Ψ₀)) (hν₂ : ContDiffOn ℝ 2 ν (Ioc 0 Ψ₀))
    (hν'' : IntegrableOn (deriv (deriv ν)) (Ioc 0 Ψ₀)) (hν₀ : ν 0 = 0) :
    (∀ (f : ℝ → ℝ) (Ψ : ℝ), 0 ≤ Ψ → IntegrableOn f (Ioc 0 Ψ) → (∀ E ≤ 0, f E = 0) →
      (∫ v : EuclideanSpace ℝ (Fin 3), f (Ψ - ‖v‖ ^ 2 / 2)) =
        4 * Real.pi * ∫ E in (0 : ℝ)..Ψ, f E * Real.sqrt (2 * (Ψ - E))) ∧
    (∃ f : ℝ → ℝ, galEddingtonSolves Ψ₀ ν f) ∧
    (∀ f₁ f₂ : ℝ → ℝ, galEddingtonSolves Ψ₀ ν f₁ → galEddingtonSolves Ψ₀ ν f₂ →
      f₁ =ᵐ[volume.restrict (Ioc 0 Ψ₀)] f₂) ∧
    (∀ f : ℝ → ℝ, galEddingtonSolves Ψ₀ ν f → ∀ᵐ E ∂(volume.restrict (Ioo 0 Ψ₀)),
      f E = 1 / (Real.sqrt 8 * Real.pi ^ 2) * deriv (galEddingtonAbel ν) E ∧
      f E = 1 / (Real.sqrt 8 * Real.pi ^ 2) *
        ((∫ Ψ in (0 : ℝ)..E, deriv (deriv ν) Ψ / Real.sqrt (E - Ψ)) +
          derivWithin ν (Icc 0 Ψ₀) 0 / Real.sqrt E)) ∧
    ((∃ f : ℝ → ℝ, galEddingtonSolves Ψ₀ ν f ∧ ∀ᵐ E ∂(volume.restrict (Ioc 0 Ψ₀)), 0 ≤ f E) ↔
      MonotoneOn (galEddingtonAbel ν) (Icc 0 Ψ₀))

end WantedExt.Physics.GalacticDynamics
